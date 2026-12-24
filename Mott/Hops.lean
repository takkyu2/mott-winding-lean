module

public import Mott.Occupation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-! # The directed particle transfer from a to b, including the number operator
when a = b. Rows are initial states and columns are final states. -/

@[expose] public section
noncomputable section

open Classical Finset Equiv Matrix

namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {N : ℕ}

/-- The occupation change for one hop. The weight will vanish for an empty source. -/
def Moves (a b : S) (u v : Occ S N) : Prop :=
  ∀ z, number v z + (if a = z then 1 else 0) = number u z + (if b = z then 1 else 0)

/-- A matrix element of b†_b b_a, with normalized number states. -/
def boson (N : ℕ) (a b : S) : Matrix (Occ S N) (Occ S N) ℝ :=
  .of fun u v => if Moves a b u v then Real.sqrt (number u a * (number v b : ℝ)) else 0

/-- On labelled configurations the hop is the sum over actual particles. -/
def move (N : ℕ) (a b : S) : Matrix (Config S N) (Config S N) ℝ :=
  .of fun x y => ∑ i, if x i = a ∧ Function.update x i b = y then 1 else 0

/-- Column-normalized orbit vectors. -/
def inclusion (S : Type) [Fintype S] [DecidableEq S] (N : ℕ) :
    Matrix (Config S N) (Occ S N) ℝ :=
  .of fun x u => if occupation x = u then (Real.sqrt (labels u).card)⁻¹ else 0

theorem Moves.symm {a b : S} {u v : Occ S N} (h : Moves a b u v) :
    Moves b a v u := fun z => (h z).symm

theorem Moves.unique {a b : S} {u v w : Occ S N} (h : Moves a b u v) (h' : Moves a b u w) :
    v = w := occ_ext fun z => Nat.add_right_cancel ((h z).trans (h' z).symm)

theorem moves_update (x : Config S N) (i : Fin N) (b : S) :
    Moves (x i) b (occupation x) (occupation (Function.update x i b)) := by
  intro z
  rw [number_eq_sum, number_eq_sum, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase (univ : Finset (Fin N)) (fun j => if x j = z then 1 else 0) (mem_univ i)]
  have h : ∑ j ∈ univ.erase i, (if Function.update x i b j = z then 1 else 0) =
      ∑ j ∈ univ.erase i, (if x j = z then 1 else 0) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h, Function.update_self]
  omega

omit [Fintype S] in
theorem move_nonneg (a b : S) (x y : Config S N) : 0 ≤ move N a b x y :=
  by
    simp only [move, of_apply]
    exact sum_nonneg fun _ _ => by split <;> simp

omit [Fintype S] in
theorem move_reverse (a b : S) (x y : Config S N) :
    move N a b x y = move N b a y x := by
  simp only [move, of_apply]
  refine sum_congr rfl fun i _ => ?_
  have rev (a b : S) (x y : Config S N) (h : x i = a ∧ Function.update x i b = y) :
      y i = b ∧ Function.update y i a = x := by
    rw [← h.2, ← h.1]
    simp
  simp only [show (x i = a ∧ Function.update x i b = y) ↔
    (y i = b ∧ Function.update y i a = x) from ⟨rev a b x y, rev b a y x⟩]

theorem move_apply_sum (a b : S) (x : Config S N) (f : Config S N → ℝ) :
    ∑ y, move N a b x y * f y = ∑ i, if x i = a then f (Function.update x i b) else 0 := by
  simp only [move, of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x i = a <;> simp [h, ite_mul]

theorem move_sum_labels (a b : S) (x : Config S N) (v : Occ S N) :
    ∑ y ∈ labels v, move N a b x y =
      if Moves a b (occupation x) v then (number (occupation x) a : ℝ) else 0 := by
  have e :
      (∑ y ∈ labels v, move N a b x y) =
      ∑ y, move N a b x y * (if occupation y = v then 1 else 0) := by
    simp [labels, sum_filter, mul_ite]
  rw [e, move_apply_sum, number_eq_sum]
  push_cast
  rw [ite_sum_zero]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x i = a
  · have hm := moves_update x i b
    rw [h] at hm
    have eq : Moves a b (occupation x) v ↔ occupation (Function.update x i b) = v :=
      ⟨fun h' => hm.unique h', fun h' => h' ▸ hm⟩
    simp [h, eq]
  · simp [h]

theorem move_balance {a b : S} {u v : Occ S N} (h : Moves a b u v) :
    ((labels u).card : ℝ) * number u a = (labels v).card * (number v b : ℝ) := by
  have row (a b : S) (u v : Occ S N) (h : Moves a b u v) :
      ∑ x ∈ labels u, ∑ y ∈ labels v, move N a b x y =
      ((labels u).card : ℝ) * number u a := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by rw [move_sum_labels, mem_labels.mp hx, ite_eq_left h]
  rw [← row _ _ _ _ h, ← row _ _ _ _ h.symm]
  rw [Finset.sum_comm (f := fun x y => move N a b x y)]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => move_reverse a b x y

theorem labels_real_pos (u : Occ S N) : (0 : ℝ) < (labels u).card := by
  exact_mod_cast card_pos.mpr (labels_nonempty u)

theorem boson_scale {a b : S} {u v : Occ S N} (h : Moves a b u v) :
    (number u a : ℝ) * (Real.sqrt (labels v).card)⁻¹ =
      (Real.sqrt (labels u).card)⁻¹ * Real.sqrt (number u a * (number v b : ℝ)) := by
  have hu := labels_real_pos u
  have hv := labels_real_pos v
  have hu' := Real.sqrt_pos.mpr hu
  have hv' := Real.sqrt_pos.mpr hv
  field_simp
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, Real.sq_sqrt (by positivity :
    0 ≤ (number u a : ℝ) * number v b)]
  linear_combination (number u a : ℝ) * move_balance h

theorem mul_inclusion {ι : Type} (K : Matrix ι (Config S N) ℝ) (x : ι) (v : Occ S N) :
    (K * inclusion S N) x v =
      (∑ y ∈ labels v, K x y) * (Real.sqrt (labels v).card)⁻¹ := by
  simp [inclusion, Matrix.mul_apply, labels, sum_mul, sum_filter, mul_ite]

theorem inclusion_mul (A : Matrix (Occ S N) (Occ S N) ℝ) (x : Config S N) (v : Occ S N) :
    (inclusion S N * A) x v =
      (Real.sqrt (labels (occupation x)).card)⁻¹ * A (occupation x) v := by
  simp [inclusion, Matrix.mul_apply, ite_mul]

/-- Exact labelled-to-occupation matrix element, including coincident endpoints. -/
theorem move_intertwines (N : ℕ) (a b : S) :
    move N a b * inclusion S N = inclusion S N * boson N a b := by
  ext x v
  rw [mul_inclusion, inclusion_mul, move_sum_labels, boson, of_apply]
  split
  · exact boson_scale ‹_›
  · simp

theorem boson_number (N : ℕ) (a : S) :
    boson N a a = diagonal fun u => (number u a : ℝ) := by
  ext u v
  have h : Moves a a u v ↔ u = v :=
    ⟨fun h => occ_ext fun z => Nat.add_right_cancel (h z).symm, by rintro rfl z; rfl⟩
  simp [boson, h, diagonal_apply]
  split
  · subst v; rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  · rfl

end Mott
