module

public import Mott.ClockErrors

/-! # All tests simultaneously at the chosen scale, uniformly in the fine time mesh -/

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

namespace Sizing
variable (h : Sizing b g K t v z H R B σ)
include h

theorem tests_cost (hr : Rows z M) :
    Real.exp (2*(8194*t)) *
      Programme.error (3*H) (M+1) R (R*z^20) (1024*t) (tolerance K) (t^2)
        (1/(z:ℝ)^140000) ≤ 1/2 := by
  have hz := h.realpos
  have hm : (↑(M+1:ℕ):ℝ) ≤ (z:ℝ)^100002 := by exact_mod_cast hr.upper
  have he : Real.exp (2*(8194*t)) * ↑(M+1:ℕ) * 3 ≤ (z:ℝ)^132779 := by
    have hh : (3:ℝ) ≤ z := by linarith only [h.large]
    refine (mul_le_mul (mul_le_mul h.penalty hm (by positivity) (by positivity))
      hh (by norm_num) (by positivity)).trans_eq ?_
    rw [← pow_add,← pow_succ]
  rw [Programme.error,← mul_assoc]
  have hs := add_le_add (add_le_add h.pace_error h.detour_error) h.backward_error
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [show (1/(z:ℝ))^150000+(1/(z:ℝ))^150000+(1/(z:ℝ))^150000 =
    3*(1/(z:ℝ))^150000 by ring,← mul_assoc]
  have hh := charge_power h.one he (by decide : 132779+1 ≤ 150000)
  rw [pow_one] at hh
  exact hh.trans (h.tiny.trans (by norm_num))

theorem outlook (hr : Rows z M) {u : ℕ} (hu : 16+12*(3*H)^3 ≤ u) :
    Outlook h.layout M R u (R*z^20) (1024*t) ((3*H)^3) (1/(z:ℝ)^140000)
      (8194*t) (1/(z:ℝ)) := by
  refine ⟨by omega,by omega,le_rfl,h.regime,h.tests_cost hr,by positivity,?_,h.rare⟩
  have he : 2*(8194*t) ≤ H := by have := h.small; have := h.height; omega
  exact_mod_cast he

end Sizing
end Schedule
end Mott
