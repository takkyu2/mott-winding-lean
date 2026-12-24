module

public import Winding.LevelPair

/-! # Controlling the negative part by the size of the parent's period -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}

def bonus (L H x y : ℝ) (n : ℕ) := ∑ k ∈ range n, reward (level L k) H x y
def signal (L H x y : ℝ) (n : ℕ) := ∑ k ∈ range n, response (level L k) H x y

theorem bonus_nonneg (hL : 0 < L) (hH : 0 ≤ H) (x y : ℝ) (n : ℕ) :
    0 ≤ bonus L H x y n :=
  sum_nonneg (fun k _ => reward_nonneg (level_pos hL k) hH _ _)

theorem signal_lower (hL : 0 < L) (hH : 0 ≤ H) (hv : 0 < v) (n : ℕ) (x y : ℝ)
    (hx : ∑ k ∈ range n, test (level L k) x ^ 2 ≤ 4*v^2) :
    bonus L H x y n - y^2/(L+H) * (6*v) ≤ signal L H x y n := by
  have he := sum_le_sum (s := range n) (fun k _ => response_bound hL hH v hv k x y)
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← sum_div,← mul_sum] at he
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _) he
  have hh := (div_le_div_of_nonneg_right hx hv.le).trans_eq
    (show 4*v^2/v = 4*v by field_simp)
  linarith only [hh,mul_le_mul_of_nonneg_left (test_sum hL n (x-y)) hv.le]

theorem signal_global (hL : 0 < L) (hH : 0 ≤ H) (n : ℕ) (x y : ℝ) :
    -(y^2/(L+H) * 6) ≤ signal L H x y n := by
  have hh := signal_lower hL hH zero_lt_one n x y
    ((test_sum hL _ _).trans (by norm_num))
  rw [mul_one] at hh
  linarith only [hh,bonus_nonneg hL hH x y n]

theorem signal_small (hL : 0 < L) (hH : 0 ≤ H) (hv : 0 < v) (n : ℕ) (y : ℝ)
    (hx : x^2 ≤ v^2*L) :
    bonus L H x y n - y^2/(L+H) * (6*v) ≤ signal L H x y n := by
  refine signal_lower hL hH hv n _ _ ((test_small hL _ _).trans ?_)
  rw [div_le_iff₀ hL,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

end Mott.Wind.Level
