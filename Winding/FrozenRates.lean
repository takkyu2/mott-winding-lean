module

public import Winding.FrozenRate

/-! # The full dyadic response bound in terms of a squared residual -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

open Level
variable {U W M H L d R : ℝ}

theorem rates_sum (hL : 0 < L) (hU : 0 ≤ U) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (he : (W-U*H)^2 ≤ 4*(W+U*H)*R) (n : ℕ) :
    ∑ k ∈ range n, W*(rate (level L k) U W - amp (level L k) H)^2 ≤
      (80/(L+H))*R := by
  rcases le_total (U*H) (4*W) with hn|hn
  · refine (sum_le_sum (s := range n) fun k _ =>
      near_rate (level_pos hL k) hU hW hH hR he hn).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (amp_sum hL hH n)
      (by positivity : 0 ≤ 20*R)).trans_eq ?_
    ring
  have hp : U*H ≤ 20*R := by
    by_contra! hb
    have ht : 0 < U*H := by linarith
    have hw : W+U*H ≤ 2*(U*H) := by linarith
    have hl : (U*H)^2 / 2 ≤ (W-U*H)^2 := by
      have hm := pow_le_pow_left₀ (by positivity : 0 ≤ 3*(U*H)/4)
        (by linarith : 3*(U*H)/4 ≤ U*H-W) 2
      nlinarith [sq_nonneg (U*H)]
    linarith only [he,mul_le_mul_of_nonneg_right hw hR,hl,mul_lt_mul_of_pos_left hb ht,
      mul_nonneg ht.le hR]
  rcases hU.eq_or_lt with h0|hu
  · have hw : W = 0 := by rw [← h0,zero_mul] at hn; linarith
    simp only [hw,zero_mul,sum_const_zero]
    positivity
  refine (rates_crude hL hu hW hH hn n).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem residual_estimate (hW : 0 ≤ W) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hm : M ≤ U*H) (he : (W-M)^2 ≤ 2*(W+M)*R) :
    (W-U*H)^2 ≤ 4*(W+U*H)*(R+(U*H-M)) := by
  have hp := sub_nonneg.mpr hm
  have ht := mul_le_mul_of_nonneg_right (add_le_add_right hm W) hR
  have hn : U*H-M ≤ W+U*H := by linarith
  linarith only [he,ht,mul_le_mul_of_nonneg_right hn hp,sq_nonneg (W-M+(U*H-M)),
    sq_nonneg (U*H-M)]

end Mott.Wind.Freeze
