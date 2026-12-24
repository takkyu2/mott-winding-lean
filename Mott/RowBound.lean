module

public import Mott.Gibbs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Row bounds for positive semigroups with arbitrary diagonal energy -/

@[expose] public section
noncomputable section

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace Mott

variable {X : Type} [Fintype X] [DecidableEq X]

theorem rows_pow {K : Matrix X X ℝ} {a : ℝ} (h : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y ≤ a) (n : ℕ) (x : X) :
    ∑ y, (K ^ n) x y ≤ a ^ n := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    have ha : 0 ≤ a := (sum_nonneg fun y _ => h x y).trans (hrow x)
    simp only [pow_succ', Matrix.mul_apply]
    rw [sum_comm]
    calc
      _ ≤ ∑ z, K x z * a ^ n := sum_le_sum fun z _ => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (ih z) (h x z)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hrow x) (pow_nonneg ha _)

theorem rows_exp_of_nonneg {K : Matrix X X ℝ} {a : ℝ} (h : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y ≤ a) (x : X) :
    ∑ y, exp K x y ≤ Real.exp a := by
  have hs := hasSum_sum (s := univ) (f := fun y (n : ℕ) =>
    (n.factorial : ℝ)⁻¹ • (K ^ n) x y) (a := fun y => exp K x y)
      (fun y _ => matrix_series_entry K x y)
  rw [Real.exp_eq_exp_ℝ]
  refine hasSum_le (fun n => ?_) hs (exp_series_hasSum_exp' (𝕂 := ℝ) a)
  simp only [smul_eq_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (rows_pow h hrow n x) (by positivity)

/-- Off-diagonal positivity suffices. No dimension factor on the row bound. -/
theorem rows_exp {K : Matrix X X ℝ} {a : ℝ} (h : ∀ x y, x ≠ y → 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y ≤ a) :
    (∀ x y, 0 ≤ exp K x y) ∧ ∀ x, ∑ y, exp K x y ≤ Real.exp a := by
  let c := ∑ x, |K x x|
  let B := K + c • (1 : Matrix X X ℝ)
  have hn (x y : X) : 0 ≤ B x y := by
    by_cases hxy : x = y
    · subst y
      have hc : |K x x| ≤ c := single_le_sum (f := fun z => |K z z|)
        (fun _ _ => abs_nonneg _) (mem_univ x)
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [neg_le_abs (K x x)]
    · simpa [B, Matrix.one_apply, hxy] using h x y hxy
  have hr (x : X) : ∑ y, B x y ≤ a + c := by
    simpa [B, sum_add_distrib, Matrix.one_apply, mul_ite] using
      add_le_add_left (hrow x) c
  have he : exp B = Real.exp c • exp K := exp_shift K c
  constructor
  · intro x y
    have hh := exp_entry_nonneg hn x y
    rw [he, Matrix.smul_apply, smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right hh (Real.exp_pos c)
  · intro x
    have hh := rows_exp_of_nonneg hn hr x
    rw [he, add_comm a c, Real.exp_add] at hh
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum] at hh
    exact (mul_le_mul_iff_right₀ (Real.exp_pos c)).mp hh

omit [DecidableEq X] in
theorem rows_mul {K B : Matrix X X ℝ} {a b : ℝ} (h : ∀ x y, 0 ≤ K x y)
    (hK : ∀ x, ∑ y, K x y ≤ a) (hB : ∀ x, ∑ y, B x y ≤ b) (hb : 0 ≤ b) (x : X) :
    ∑ y, (K * B) x y ≤ a * b := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  calc
    _ ≤ ∑ z, K x z * b := sum_le_sum fun z _ => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hB z) (h x z)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hK x) hb

end Mott
