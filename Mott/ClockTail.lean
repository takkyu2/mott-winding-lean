module

public import Mott.ClockSheet

/-! # Exponential margins for all three failure events of the clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter Chime BoxGrid Atlas
namespace Schedule

variable {b g H K a R B j k₀ M C S t v : ℕ} {σ s : ℝ}
variable {z : ℕ}

set_option exponentiation.threshold 200000

theorem binary_exp (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  simpa only [mul_one,Real.exp_nat_mul] using
    ((pow_le_pow_left₀ (by norm_num) he n).trans_eq (Real.exp_nat_mul 1 n).symm)

theorem exp_binary (n : ℕ) : Real.exp n ≤ (4:ℝ)^n := by
  have he : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
  simpa only [mul_one] using
    ((Real.exp_nat_mul 1 n).trans_le (pow_le_pow_left₀ (Real.exp_pos _).le he n))

namespace Sizing
variable (h : Sizing b g K t v z H R B σ)
include h

theorem exp_bound {x : ℝ} {d : ℕ} (hx : x ≤ -((↑(t*d:ℕ)):ℝ)) :
    Real.exp x ≤ (1/z:ℝ)^d := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [Real.exp_neg,h.power,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,← pow_mul]
  exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (binary_exp _)

theorem decay : 128*(t*exponent v K) ≤ t^2 := by
  rw [sq,show 128*(t*exponent v K) = t*(128*exponent v K) by ring]
  exact Nat.mul_le_mul_left _ h.paid

theorem absence : Real.exp (-((↑(t^2:ℕ)):ℝ)/32) ≤ (1/z:ℝ)^(exponent v K) := by
  apply h.exp_bound
  have hd : (128:ℝ)*↑(t*exponent v K:ℕ) ≤ ↑(t^2:ℕ) := by exact_mod_cast h.decay
  linarith only [hd,Nat.cast_nonneg (α := ℝ) (t*exponent v K)]

theorem slow : Real.exp (-(R:ℝ)) ≤ (1/z:ℝ)^(exponent v K) := by
  apply h.exp_bound
  exact neg_le_neg (Nat.cast_le.mpr (by have := h.decay; have := h.span_ge; omega))

theorem watch_error : (1/2:ℝ)^(t^2) ≤ (1/z:ℝ)^(exponent v K) := by
  rw [h.power,Nat.cast_pow,Nat.cast_ofNat,show 1/(2:ℝ)^t = (1/2:ℝ)^t by rw [div_pow,one_pow],← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := h.decay; omega)

theorem backward :
    Real.exp (1/4 - ↑(R*z^20:ℕ)/64) ≤ (1/z:ℝ)^(exponent v K) := by
  have he : 64*(t*exponent v K)+16 ≤ R*z^20 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos h.pos 20))
    have := h.decay
    have := h.span_ge
    have := h.duration
    have := h.long
    omega
  apply h.exp_bound
  have hh : (64:ℝ)*↑(t*exponent v K:ℕ)+16 ≤ ↑(R*z^20:ℕ) := by exact_mod_cast he
  linarith only [hh]

theorem rare : Real.exp (2-8194*t) ≤ (1/z:ℝ)^8192 := by
  apply h.exp_bound
  push_cast
  linarith only [show (1:ℝ) ≤ t by exact_mod_cast h.time]

theorem penalty : Real.exp (2*(8194*t)) ≤ (z:ℝ)^32776 := by
  rw [show 2*(8194*(t:ℝ)) = ↑(t*16388:ℕ) by push_cast; ring]
  refine (exp_binary _).trans_eq ?_
  rw [show (4:ℝ) = 2^2 by norm_num,h.power,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul]
  congr 1; omega

end Sizing
end Schedule
end Mott
