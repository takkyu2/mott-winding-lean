module

public import Mott.Sealed

/-! # Additive particle excess and multiplicative weights when splitting a film -/

@[expose] public section
noncomputable section

open Classical Matrix Finset
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ} {z u : Film S K n m} {G : Vicinity S}
  {A D : Finset (Cell S m)}

/-- Signed charge relative to filling one. -/
def excess (z : Film S K n m) : ℤ :=
  (∑ x, (initial z x : ℤ)) - Fintype.card S

def localWeight (B : Matrix S S ℝ) (h t : ℝ) (z : Film S K n m) :=
  ∏ j, ∏ i, drawWeight B h t (z j i)

def closedW (B : Matrix S S ℝ) (h t : ℝ) (z : Film S K n m) :=
  filmWeight B h t glue z

omit [DecidableEq S] in
theorem excess_zero (z : Film S K n m) :
    excess z = 0 ↔ ∑ x, initial z x = Fintype.card S := by
  rw [excess, sub_eq_zero, ← Nat.cast_sum, Nat.cast_inj]

theorem filmWeight_valid {g : Join S} (hv : Valid z) :
    filmWeight B h t g z = localWeight B h t z * g (finalCount z) (initial z) := by
  unfold Valid at hv
  rw [← board_eq, board, ite_eq_left hv]
  rfl

theorem closedW_eq (hz : Closed z) : closedW B h t z = localWeight B h t z := by
  rw [closedW, filmWeight_valid hz.1, glue, ite_eq_left hz.2, mul_one]

theorem closed_of_ne (hz : closedW B h t z ≠ 0) : Closed z := by
  have hv : Valid z := film_linked hz
  refine ⟨hv, ?_⟩
  by_contra he
  exact hz (by rw [closedW, filmWeight_valid hv, glue, ite_eq_right he, mul_zero])

theorem closedW_nonneg (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (z : Film S K n m) :
    0 ≤ closedW B h t z := filmWeight_nonneg hb ht (fun _ _ => (glue_mild _ _).1) _

theorem excess_splice (A : Finset (Cell S m)) (z u : Film S K n m) :
    excess (splice A z u) + excess (splice A u z) = excess z + excess u := by
  unfold excess
  rw [sub_add_sub_comm, sub_add_sub_comm (∑ x, (initial z x : ℤ)), ← sum_add_distrib,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun a _ => by
    simp only [initial, beginTape, splice_input]
    split <;> first | rfl | exact add_comm _ _

theorem localWeight_splice (A : Finset (Cell S m)) (z u : Film S K n m) :
    localWeight B h t (splice A z u) * localWeight B h t (splice A u z) =
      localWeight B h t z * localWeight B h t u := by
  unfold localWeight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold drawWeight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  simp only [splice]
  split <;> first | rfl | exact mul_comm _ _

variable [NeZero K]

omit [DecidableEq S] in
@[simp] theorem excess_blank : excess (blank (S := S) (K := K) (n := n) (m := m)) = 0 := by
  simp [excess, initial, beginTape, blank_input]

theorem localWeight_blank (hb : ∀ x, B x x = 0) :
    localWeight B h t (blank (K := K) (n := n) (m := m)) = 1 := by
  simp [localWeight, blank, drawWeight, rowWeight, idle, leg, hb]

theorem closedW_blank (hb : ∀ x, B x x = 0) :
    closedW B h t (blank (K := K) (n := n) (m := m)) = 1 :=
  (closedW_eq blank_closed).trans (localWeight_blank hb)

omit [NeZero K] in
theorem complement_splice (A : Finset (Cell S m)) (z u : Film S K n m) :
    splice A u z = splice Aᶜ z u := by
  funext j i x
  by_cases he : (j,x) ∈ A <;> simp [splice,he]

theorem excess_split (A : Finset (Cell S m)) (z : Film S K n m) :
    excess (restrictTo A z) + excess (restrictTo Aᶜ z) = excess z := by
  have he := excess_splice A z blank
  rw [complement_splice A z blank, excess_blank, add_zero] at he
  exact he

theorem localWeight_split (hb : ∀ x, B x x = 0) (A : Finset (Cell S m)) (z : Film S K n m) :
    localWeight B h t (restrictTo A z) * localWeight B h t (restrictTo Aᶜ z) =
      localWeight B h t z := by
  have he := localWeight_splice (B := B) (h := h) (t := t) A z blank
  rw [complement_splice A z blank, localWeight_blank hb, mul_one] at he
  exact he

theorem restrict_id (hs : support z ⊆ A) : restrictTo A z = z := by
  funext j i x
  by_cases he : (j,x) ∈ A
  · exact splice_in he i
  · rw [restrictTo, splice_out he, vacant_row (mt (fun h => hs h) he)]
    rfl

omit [Fintype S] in
theorem restrict_splice_left (A : Finset (Cell S m)) (z u : Film S K n m) :
    restrictTo A (splice A z u) = restrictTo A z := by
  funext j i x
  by_cases hx : (j,x) ∈ A <;> simp [restrictTo, splice, hx]

theorem restrict_splice_right (A : Finset (Cell S m)) (z u : Film S K n m) :
    restrictTo Aᶜ (splice A z u) = restrictTo Aᶜ u := by
  funext j i x
  by_cases hx : (j,x) ∈ A <;> simp [restrictTo, splice, hx]

theorem restrict_compl (hs : (G.cylinder m).Sealed (support z) A) (rr : Routed G z)
    (hv : Closed z) : Closed (restrictTo Aᶜ z) := by
  have e : restrictTo Aᶜ z = restrictTo (support z \ A) z := by
    funext j i x
    by_cases hc : (j,x) ∈ support z
    · simp [restrictTo,splice,hc]
    · have hu := vacant_row hc i
      by_cases ha : (j,x) ∈ A <;> simp [restrictTo,splice,hc,ha,hu,blank]
  rw [e]
  exact restrict_closed rr ((G.cylinder m).sealed_sdiff hs) hv

theorem closedW_split (hs : (G.cylinder m).Sealed (support z) A)
    (hsB : Supported G B) (hb : ∀ x, B x x = 0) (hz : closedW B h t z ≠ 0) :
    closedW B h t (restrictTo A z) * closedW B h t (restrictTo Aᶜ z) = closedW B h t z := by
  have rr := film_routed hsB hz
  have hv := closed_of_ne hz
  rw [closedW_eq (restrict_closed rr hs hv), closedW_eq (restrict_compl hs rr hv), closedW_eq hv]
  exact localWeight_split hb _ _

end Mott
