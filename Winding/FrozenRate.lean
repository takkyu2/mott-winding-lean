module

public import Winding.FrozenGap

/-! # Comparing two unnormalized dyadic responses -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

open Level
variable {U W M H L d R : ℝ}

def rate (d U W : ℝ) := if 0 < U then amp d (W/U) else 0

theorem near_rate (hd : 0 < d) (hU : 0 ≤ U) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (he : (W-U*H)^2 ≤ 4*(W+U*H)*R) (hn : U*H ≤ 4*W) :
    W*(rate d U W - amp d H)^2 ≤ amp d H ^ 2 * (20*R) := by
  rcases hW.eq_or_lt with hz|hw
  · rw [← hz,zero_mul]
    positivity
  have hp : 0 < U*d + W := by positivity
  have hh : rate d U W - amp d H = amp d H * ((U*H-W)/(U*d+W)) := by
    rw [rate]
    split
    next hu =>
      unfold amp
      field_simp
      ring
    next hu =>
      have hz := le_antisymm (le_of_not_gt hu) hU
      rw [hz,zero_mul,zero_mul,zero_add,zero_sub,zero_sub,neg_div,div_self hw.ne']
      ring
  rw [hh,mul_pow,mul_left_comm,div_pow,sub_sq_comm (U*H),← mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  have h₁ : W+U*H ≤ 5*W := by linarith
  have h₂ : W^2 ≤ (U*d+W)^2 :=
    pow_le_pow_left₀ hw.le (le_add_of_nonneg_left (by positivity)) _
  have h₃ : (W-U*H)^2 ≤ 20*W*R := by
    linarith only [he,mul_le_mul_of_nonneg_right h₁ hR]
  linarith only [mul_le_mul_of_nonneg_left h₃ hw.le,mul_le_mul_of_nonneg_right h₂ hR]

theorem rates_crude (hL : 0 < L) (hU : 0 < U) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : 4*W ≤ U*H) (n : ℕ) :
    ∑ k ∈ range n, W*(rate (level L k) U W - amp (level L k) H)^2 ≤
      4*(U*H)/(L+H) := by
  have hz : W/U ≤ H := by rw [div_le_iff₀ hU]; linarith
  have hh := div_nonneg hW hU.le
  have h (k : ℕ) : W*(rate (level L k) U W - amp (level L k) H)^2 ≤
      W * amp (level L k) (W/U)^2 := by
    rw [rate,ite_eq_left hU]
    have hd := level_pos hL k
    have hm : amp (level L k) H ≤ amp (level L k) (W/U) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
        (add_le_add_right hz _)
    apply mul_le_mul_of_nonneg_left _ hW
    refine pow_le_pow_left₀ (sub_nonneg.mpr hm) (sub_le_self _ ?_) _
    unfold amp
    positivity
  refine (sum_le_sum (s := range n) (fun k _ => h k)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (amp_sum hL hh n) hW).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hn hL.le,mul_nonneg hW hL.le]

end Mott.Wind.Freeze
