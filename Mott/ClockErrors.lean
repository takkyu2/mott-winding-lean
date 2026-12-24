module

public import Mott.ClockTail

/-! # Paying for the enlarged torus, arbitrary detour tests and the number of stages -/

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

theorem volume : (↑((3*H)^3:ℕ):ℝ) ≤ (z:ℝ)^(3*v+3) := by
  suffices (3*H)^3 ≤ z^(3*v+3) by exact_mod_cast this
  rw [h.side]
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by have := h.size; omega : 3 ≤ z)) _).trans_eq ?_
  rw [← pow_succ',← pow_mul]
  congr 1; omega

theorem absorb {x y : ℝ} {i : ℕ} (hp : 0 ≤ x) (hx : x ≤ (z:ℝ)^i)
    (hy : y ≤ (1/z:ℝ)^(exponent v K)) (hi : i + 150000 ≤ exponent v K) :
    x*y ≤ (1/z:ℝ)^150000 :=
  (mul_le_mul_of_nonneg_left hy hp).trans (charge_power h.one hx hi)

omit h in
theorem slack (v K : ℕ) : 2+(3*v+3)+150000 ≤ exponent v K := by
  rw [exponent,Nat.mul_add,Nat.mul_one]
  omega

theorem absence_error : 7*↑((3*H)^3:ℕ)*Real.exp (-↑(t^2:ℕ)/32) ≤ 1/4 := by
  have hz := h.realpos
  refine (h.absorb (by positivity) (i := 1+(3*v+3)) ?_ h.absence
    (by have := (slack v K); omega)).trans ?_
  · rw [pow_add,pow_one]
    exact mul_le_mul (by linarith only [h.large]) h.volume (by positivity) hz.le
  refine le_trans ?_ (h.tiny.trans (by norm_num))
  simpa only [pow_one] using pow_le_pow_of_le_one (by positivity)
    (h.tiny.trans (by norm_num)) (by decide : 1 ≤ 150000)

theorem pace_error : (↑((3*H)^3:ℕ):ℝ)*Real.exp (-(R:ℝ)) ≤ (1/z:ℝ)^150000 :=
  h.absorb (by positivity) h.volume h.slow (by have := (slack v K); omega)

theorem detour_error :
    (↑((3*H)^3:ℕ):ℝ)^(tolerance K)*(1/2:ℝ)^(t^2)/(1/(z:ℝ)^140000) ≤
      (1/z:ℝ)^150000 := by
  rw [div_div_eq_mul_div,div_one,mul_right_comm]
  refine h.absorb (by positivity) (i := (3*v+3)*tolerance K+140000) ?_ h.watch_error ?_
  · rw [pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.volume _) (by positivity)
  rw [exponent,Nat.mul_add]
  omega

theorem backward_error :
    (↑(1024*t:ℕ):ℝ)*(9*↑((3*H)^3:ℕ)*Real.exp (1/4-↑(R*z^20:ℕ)/64)) ≤
      (1/z:ℝ)^150000 := by
  rw [← mul_assoc,← mul_assoc]
  refine h.absorb (by positivity) (i := 2+(3*v+3)) ?_ h.backward (slack v K)
  rw [pow_add,sq]
  exact mul_le_mul (mul_le_mul
    (by exact_mod_cast (by have := h.small; omega : 1024*t ≤ z))
    (by linarith only [h.large]) (by norm_num) h.realpos.le)
    h.volume (by positivity) (by positivity)

theorem regime : Programme.Regime (3*H) R (R*z^20) (1024*t) (tolerance K) (t^2)
    (1/(z:ℝ)^140000) := by
  have ht := Nat.le_self_pow (by decide : 2 ≠ 0) t
  have hz := h.realpos
  exact ⟨h.watch.trans ht,h.detour.trans ht,h.clock.ge,
    by have := h.small; have := h.height; omega,h.absence_error,h.starts,
    by have := h.width; omega,by positivity⟩

end Sizing
end Schedule
end Mott
