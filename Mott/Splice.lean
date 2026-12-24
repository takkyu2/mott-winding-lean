module

public import Mott.SpaceTime

/-! # Cutting the routing data at a set of cells
An isolated cut is one crossed by none of the directed spatial legs. -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}
  {A : Finset (Cell S m)} {z u : Film S K n m} {x y : S} {j : Fin (m+1)}

def splice (A : Finset (Cell S m)) (z u : Film S K n m) : Film S K n m :=
  fun j i x => if (j,x) ∈ A then z j i x else u j i x

def Isolated (A : Finset (Cell S m)) (z : Film S K n m) : Prop :=
  ∀ j i x k, (j,x) ∈ A ↔ (j,(z j i x).2 k) ∈ A

def Routed (G : Vicinity S) (z : Film S K n m) : Prop :=
  ∀ j i x k, (z j i x).2 k ∈ G.hood x

omit [Fintype S] in
theorem splice_in (hx : (j,x) ∈ A) (i : Fin (n+1)) :
    splice A z u j i x = z j i x := ite_eq_left hx

omit [Fintype S] in
theorem splice_out (hx : (j,x) ∉ A) (i : Fin (n+1)) :
    splice A z u j i x = u j i x := ite_eq_right hx

omit [Fintype S] in
theorem Isolated.zero_left (h : Isolated A z) (hx : (j,x) ∈ A) (hy : (j,y) ∉ A)
    (i : Fin (n+1)) : send (z j i x) y = 0 := by
  refine (send_zero _ _).mpr fun k he => hy ?_
  rw [← he]
  exact (h j i x k).mp hx

omit [Fintype S] in
theorem Isolated.zero_right (h : Isolated A z) (hx : (j,x) ∉ A) (hy : (j,y) ∈ A)
    (i : Fin (n+1)) : send (z j i x) y = 0 := by
  refine (send_zero _ _).mpr fun k he => hx ((h j i x k).mpr ?_)
  rw [he]; exact hy

omit [Fintype S] in
theorem splice_send (hz : Isolated A z) (hu : Isolated A u) (x y : S)
    (j : Fin (m+1)) (i : Fin (n+1)) :
    send (splice A z u j i x) y =
      if (j,y) ∈ A then send (z j i x) y else send (u j i x) y := by
  by_cases hx : (j,x) ∈ A <;> by_cases hy : (j,y) ∈ A
  · rw [splice_in hx, ite_eq_left hy]
  · rw [splice_in hx, ite_eq_right hy, hz.zero_left hx hy, hu.zero_left hx hy]
  · rw [splice_out hx, ite_eq_left hy, hz.zero_right hx hy, hu.zero_right hx hy]
  · rw [splice_out hx, ite_eq_right hy]

theorem splice_arrive (hz : Isolated A z) (hu : Isolated A u) (y : S)
    (j : Fin (m+1)) (i : Fin (n+1)) :
    arrive (splice A z u j i) y =
      if (j,y) ∈ A then arrive (z j i) y else arrive (u j i) y := by
  by_cases hy : (j,y) ∈ A <;> simp only [arrive, splice_send hz hu, hy, ite_true, ite_false]

omit [Fintype S] in
theorem splice_input (z u : Film S K n m) (A : Finset (Cell S m)) (y : S)
    (j : Fin (m+1)) (i : Fin (n+1)) :
    input (splice A z u j i) y =
      if (j,y) ∈ A then input (z j i) y else input (u j i) y := by
  by_cases hy : (j,y) ∈ A <;> simp [input,splice,hy]

theorem splice_inward (hz : Isolated A z) (hu : Isolated A u) (y : S)
    (j : Fin (m+1)) (i : Fin (n+1)) :
    inward y (splice A z u j i) =
      if (j,y) ∈ A then inward y (z j i) else inward y (u j i) := by
  by_cases hy : (j,y) ∈ A <;> simp only [inward, splice_send hz hu, hy, ite_true, ite_false]

theorem splice_linked (hz : Isolated A z) (hu : Isolated A u) (j : Fin (m+1))
    (hl : Linked (z j)) (hl' : Linked (u j)) : Linked (splice A z u j) := by
  intro i
  funext x
  rw [splice_arrive hz hu, splice_input, hl i, hl' i]

theorem film_routed {B : Matrix S S ℝ} {h t : ℝ} {g : Join S} {G : Vicinity S}
    (hs : Supported G B) (hw : filmWeight B h t g z ≠ 0) : Routed G z := by
  intro j i x k
  rw [← board_eq, board] at hw
  split at hw
  · have hj := prod_ne_zero_iff.mp (left_ne_zero_of_mul hw) j (mem_univ _)
    have hi := prod_ne_zero_iff.mp hj i (mem_univ _)
    have hx : rowWeight B h t x (z j i x) ≠ 0 := prod_ne_zero_iff.mp hi x (mem_univ _)
    exact hs.leg (prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) k (mem_univ _))
  · contradiction

variable [NeZero K]

def blank : Film S K n m := fun _ _ x => idle x

def restrictTo (A : Finset (Cell S m)) (z : Film S K n m) : Film S K n m :=
  splice A z blank

omit [Fintype S] [DecidableEq S] in
theorem blank_isolated (A : Finset (Cell S m)) : Isolated A (blank (K := K) (n := n)) :=
  fun _ _ _ _ => Iff.rfl

theorem blank_clear (j : Fin (m+1)) (x : S) : Clear (blank (K := K) (n := n) j) x := by
  intro i
  refine ⟨rfl, (inward_zero _ _).mpr ?_⟩
  exact fun b h => (send_zero _ _).mpr fun _ => h

@[simp] theorem support_blank : support (blank (S := S) (K := K) (n := n) (m := m)) = ∅ := by
  ext ⟨j,x⟩
  simp [blank_clear]

theorem splice_support (hz : Isolated A z) (hu : Isolated A u) :
    support (splice A z u) = (support z ∩ A) ∪ (support u \ A) := by
  ext ⟨j,x⟩
  by_cases hx : (j,x) ∈ A <;>
    simp [mem_support, Clear, splice_inward hz hu, hx, splice]

theorem support_restrict (hz : Isolated A z) :
    support (restrictTo A z) = support z ∩ A := by
  rw [restrictTo, splice_support hz (blank_isolated _), support_blank]
  simp

theorem reconstruct (A : Finset (Cell S m)) (z : Film S K n m) :
    splice A (restrictTo A z) (restrictTo Aᶜ z) = z := by
  funext j i x
  by_cases hx : (j,x) ∈ A <;> simp [restrictTo, splice, hx]

end Mott
