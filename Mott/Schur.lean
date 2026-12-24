module

public import Mott.SpatialSum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Operator norm on the complex one-particle space -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open Filter
variable {r β C c q B : ℝ}

/-- One-body matrix on complex ℓ² with its induced operator norm. -/
def densityOperator (L : ℕ) (r β : ℝ) :
    EuclideanSpace ℂ (Site L) →L[ℂ] EuclideanSpace ℂ (Site L) :=
  (Matrix.toEuclideanLin (Matrix.of fun x y : Site L => (G r β x y : ℂ))).toContinuousLinearMap

theorem density_action (x : Site L) (f : EuclideanSpace ℂ (Site L)) :
    densityOperator L r β f x = ∑ y, (G r β x y : ℂ) * f y := rfl

theorem schur (hB : 0 ≤ B) (hr : ∀ x : Site L, ∑ y, |G r β x y| ≤ B)
    (hc : ∀ y : Site L, ∑ x, |G r β x y| ≤ B) : ‖densityOperator L r β‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun f => ?_
  rw [← sq_le_sq₀ (by positivity) (by positivity),EuclideanSpace.norm_sq_eq,mul_pow,
    EuclideanSpace.norm_sq_eq]
  have he (x : Site L) :
      ‖densityOperator L r β f x‖^2 ≤ B * ∑ y, |G r β x y| * ‖f y‖^2 := by
    rw [density_action]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine le_trans (b := (∑ y, |G r β x y|) * ∑ y, |G r β x y| * ‖f y‖^2) ?_
      (mul_le_mul_of_nonneg_right (hr x) (sum_nonneg fun _ _ => by positivity))
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
      (fun _ _ => by positivity) ?_
    intro y _
    exact le_of_eq (by ring)
  refine (sum_le_sum fun x _ => he x).trans ?_
  rw [← mul_sum,sum_comm,sq B,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc y) (sq_nonneg _)

theorem density_decay [NeZero L] (hC : 0 < C) (hc : 0 < c)
    (he : ∀ x y : Site L, |G r β x y| ≤ C * Real.exp (-c * (separation x y : ℝ))) :
    ‖densityOperator L r β‖ ≤ C * (2/(1-Real.exp (-c)))^3 := by
  have hl : 0 < 1-Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine schur (by positivity) (fun x => ?_) (fun y => ?_)
  · refine (sum_le_sum fun y _ => he x y).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (spatial_sum hc _) hC.le
  refine (sum_le_sum fun x _ => he x y).trans ?_
  rw [← mul_sum]
  simp_rw [sep_symm _ y]
  exact mul_le_mul_of_nonneg_left (spatial_sum hc _) hC.le

end Mott
