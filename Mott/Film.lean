module

public import Mott.Rates

/-! # Spacetime support, boundary matching and the open insertion -/

@[expose] public section
noncomputable section
open Classical Finset Matrix

namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}
  {h t w : ℝ} {B : Matrix S S ℝ}

abbrev Cell (S : Type) (m : ℕ) := Fin (m+1) × S

def face (A : Finset (Cell S m)) (j : Fin (m+1)) : Finset S :=
  univ.filter (fun x => (j,x) ∈ A)

@[simp] theorem mem_face {A : Finset (Cell S m)} {j : Fin (m+1)} {x : S} :
    x ∈ face A j ↔ (j,x) ∈ A := by simp [face]

theorem face_sum (A : Finset (Cell S m)) : ∑ j, (face A j).card = A.card := by
  have h : ∑ c : Cell S m, (if c ∈ A then 1 else 0 : ℕ) = A.card := by simp
  rw [Fintype.sum_prod_type] at h
  simpa [face] using h

def beginTape (z : Tape S K n) : S → ℕ := input (z 0)

def endTape (z : Tape S K n) : S → ℕ := arrive (z (Fin.last n))

def initial (z : Film S K n m) : S → ℕ := beginTape (z 0)

def finalCount (z : Film S K n m) : S → ℕ := endTape (z (Fin.last m))

def Matched (z : Film S K n m) : Prop :=
  ∀ j : Fin m, endTape (z j.castSucc) = beginTape (z j.succ)

def filmWeight (B : Matrix S S ℝ) (h t : ℝ) (g : Join S) (z : Film S K n m) : ℝ :=
  (period K n m B h t).wt z * g (finalCount z) (initial z)

theorem strip_eq (B : Matrix S S ℝ) (h t : ℝ) (z : Tape S K n) :
    (strip K n B h t).wt z =
      if Linked z then ∏ i, drawWeight B h t (z i) else 0 := by
  simp only [strip, Record.block, Record.Match, micro, Linked]
  congr 1

theorem filmWeight_eq (B : Matrix S S ℝ) (h t : ℝ) (g : Join S) (z : Film S K n m) :
    filmWeight B h t g z =
      (if Matched z then ∏ j, (strip K n B h t).wt (z j) else 0) *
        g (finalCount z) (initial z) := by
  have he : (strip K n B h t).Match z ↔ Matched z := Iff.rfl
  simp only [filmWeight, period, Record.block, he]

theorem filmWeight_nonneg (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) {g : Join S}
    (hg : ∀ v u, 0 ≤ g v u) (z : Film S K n m) : 0 ≤ filmWeight B h t g z :=
  mul_nonneg (Record.wt_nonneg (R := strip K n B h t) (strip_nonneg hb ht) z) (hg _ _)

theorem film_linked {z : Film S K n m} {g : Join S} (hz : filmWeight B h t g z ≠ 0) :
    Matched z ∧ ∀ j, Linked (z j) := by
  rw [filmWeight_eq] at hz
  split at hz
  · rename_i hm
    refine ⟨hm,fun j => ?_⟩
    have hj := prod_ne_zero_iff.mp (left_ne_zero_of_mul hz) j (mem_univ _)
    rw [strip_eq] at hj
    split at hj
    · assumption
    · contradiction
  · simp at hz

theorem filmSum_as_filter (K n m p : ℕ) (B : Matrix S S ℝ) (h t : ℝ) (g : Join S) :
    filmSum K n m p B h t g = ∑ z : Film S K n m,
      if ∑ x, initial z x = p then filmWeight B h t g z else 0 := by
  rfl

variable [NeZero K]

def support (z : Film S K n m) : Finset (Cell S m) :=
  univ.filter fun c => c.2 ∈ active (z c.1)

@[simp] theorem mem_support {z : Film S K n m} {j : Fin (m+1)} {x : S} :
    (j,x) ∈ support z ↔ x ∈ active (z j) := by simp [support]

@[simp] theorem face_support (z : Film S K n m) (j : Fin (m+1)) :
    face (support z) j = active (z j) := by ext; rw [mem_face, mem_support]

theorem support_eq {z : Film S K n m} {A : Finset (Cell S m)} :
    support z = A ↔ ∀ j, active (z j) = face A j := by
  constructor
  · rintro rfl j; exact (face_support z j).symm
  · intro h
    ext ⟨j,x⟩
    rw [mem_support, h, mem_face]

def mark (z : Tape S K n) : ℝ := Real.exp (localPop (active z) (beginTape z))

theorem mark_ge (z : Tape S K n) : 1 ≤ mark z :=
  Real.one_le_exp_iff.mpr (localPop_nonneg _ _)

def Mild (g : Join S) : Prop := ∀ (v u : S → ℕ),
  0 ≤ g v u ∧ (g v u ≤ 1 ∨ ∃ a, g v u ≤ v a)

omit [DecidableEq S] in
theorem glue_mild : Mild (glue (S := S)) := by
  intro v u
  unfold glue
  split <;> simp

theorem openJoin_mild (a b : S) : Mild (openJoin a b) := by
  intro v u
  unfold openJoin
  split
  · exact ⟨Nat.cast_nonneg _, Or.inr ⟨a, le_rfl⟩⟩
  · simp

theorem marked_product (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    {g : Join S} (hg : Mild g) (z : Film S K n m) :
    filmWeight B h t g z ≤ ∏ j, mark (z j) * (strip K n B h t).wt (z j) := by
  have hs (j : Fin (m+1)) := strip_nonneg (h := h) hb ht (z j)
  by_cases hz : filmWeight B h t g z = 0
  · rw [hz]
    exact prod_nonneg fun j _ => mul_nonneg (zero_le_one.trans (mark_ge _)) (hs j)
  have hm := film_linked hz
  rw [filmWeight_eq, ite_eq_left hm.1, prod_mul_distrib, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => hs j)
  have hlast : g (finalCount z) (initial z) ≤ mark (z (Fin.last m)) := by
    rcases (hg (finalCount z) (initial z)).2 with he|⟨a, he⟩
    · exact he.trans (mark_ge _)
    · exact he.trans (last_bound (hm.2 _) a)
  refine hlast.trans ?_
  simp only [mark, ← Real.exp_sum, Real.exp_le_exp]
  exact single_le_sum (f := fun j => localPop (active (z j)) (beginTape (z j)))
    (fun _ _ => localPop_nonneg _ _) (mem_univ (Fin.last m))

end Mott
