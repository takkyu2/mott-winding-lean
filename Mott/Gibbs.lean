module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Positivity

/-! # Exact finite-dimensional heat kernels and their nonnegative expansion -/

@[expose] public section
noncomputable section
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator

namespace Mott

variable {X Y 𝕜 : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [RCLike 𝕜]

theorem matrix_series (K : Matrix X X 𝕜) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • K ^ n) (exp K) :=
  exp_series_hasSum_exp' K

theorem matrix_series_entry (K : Matrix X X 𝕜) (x y : X) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (K ^ n) x y) (exp K x y) := by
  let f : Matrix X X 𝕜 →+ 𝕜 :=
    { toFun := fun M => M x y, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (matrix_series K).map f (continuous_id.matrix_elem x y)

theorem pow_intertwine {K : Matrix X X 𝕜} {A : Matrix Y Y 𝕜} {B : Matrix X Y 𝕜}
    (h : K * B = B * A) (n : ℕ) : K ^ n * B = B * A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

theorem exp_intertwine {K : Matrix X X 𝕜} {A : Matrix Y Y 𝕜} {B : Matrix X Y 𝕜}
    (h : K * B = B * A) : exp K * B = B * exp A := by
  have hs : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • K ^ n * B) (exp K * B) :=
    (matrix_series K).map (mulRightLinearMap X 𝕜 B) (continuous_id.matrix_mul continuous_const)
  have ht : HasSum (fun n : ℕ => B * ((n.factorial : ℝ)⁻¹ • A ^ n)) (B * exp A) :=
    (matrix_series A).map (mulLeftLinearMap Y 𝕜 B) (continuous_const.matrix_mul continuous_id)
  simp only [Matrix.smul_mul, pow_intertwine h] at hs
  simp only [Matrix.mul_smul] at ht
  exact hs.unique ht

theorem entries_pow_nonneg {K : Matrix X X ℝ} (h : ∀ x y, 0 ≤ K x y)
    (n : ℕ) (x y : X) : 0 ≤ (K ^ n) x y := by
  induction n generalizing x y with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (ih _ _) (h _ _)

theorem exp_entry_nonneg {K : Matrix X X ℝ} (h : ∀ x y, 0 ≤ K x y)
    (x y : X) : 0 ≤ exp K x y := by
  rw [← (matrix_series_entry K x y).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (entries_pow_nonneg h n x y)

theorem exp_entry_diag {K : Matrix X X ℝ} (h : ∀ x y, 0 ≤ K x y)
    (x : X) : 1 ≤ exp K x x := by
  have t := (matrix_series_entry K x x).summable.le_tsum 0
    (fun n _ => mul_nonneg (by positivity) (entries_pow_nonneg h n x x))
  simpa using (t.trans_eq (matrix_series_entry K x x).tsum_eq)

theorem exp_shift (K : Matrix X X 𝕜) (a : ℝ) :
    exp (K + a • (1 : Matrix X X 𝕜)) = Real.exp a • exp K := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right K).smul_right a)]
  have e : exp (a • (1 : Matrix X X 𝕜)) = Real.exp a • (1 : Matrix X X 𝕜) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
    exact (algebraMap_exp_comm (𝔸 := Matrix X X 𝕜) a).symm
  rw [e, Matrix.mul_smul, Matrix.mul_one]

end Mott
