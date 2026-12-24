module

public import Mott.RowCount

/-! # Uniform cost, entropy and row length estimates for the clock -/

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

theorem charge_power {x y : ℝ} {i a d : ℕ} (hy : 1 ≤ y) (hx : x ≤ y^i)
    (he : i+d ≤ a) : x * (1/y)^a ≤ (1/y)^d := by
  have hp := zero_lt_one.trans_le hy
  rw [div_pow,div_pow,one_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans
    (by rw [← pow_add]; exact pow_le_pow_right₀ hy he)

namespace Sizing
variable (h : Sizing b g K t v z H R B σ)
include h

theorem tiny : 1/(z:ℝ) ≤ 1/1024 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith only [h.large])

theorem tests : (b:ℝ)^6 * (1/z:ℝ) ≤ 1/2 := by
  have hz := h.realpos
  rw [mul_one_div,div_le_div_iff₀ hz (by norm_num),one_mul,mul_comm]
  exact_mod_cast h.floor

theorem price :
    2*(h.layout.cost*h.layout.K) ≤ (↑(z^16:ℕ):ℝ)*((1/z:ℝ)^5)^2 := by
  have hz := h.realpos
  refine h.cost.trans ?_
  rw [Nat.cast_pow,div_pow,div_pow,one_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ h.one (by decide)

variable (hr : Rows z M)
include hr

theorem options_le : options M H B K ≤ z^(100003+3*v) := by
  rw [options,h.side]
  refine (Nat.mul_le_mul hr.upper (Nat.mul_le_mul_left _ h.list)).trans_eq ?_
  rw [← pow_mul,← pow_succ,← pow_add]
  congr 1; omega

theorem crowded :
    (options M H B K:ℝ) * (1/(z:ℝ))^K ≤ (1/(z:ℝ))^32768 :=
  charge_power h.one (by exact_mod_cast h.options_le hr : (options M H B K:ℝ) ≤
      (z:ℝ)^(100003+3*v)) (by have := h.count; omega)

theorem range : RangeOK h.layout (z^66000) (z^16) M := by
  have hl : z^66000 + z^16 < M+1 := calc
    _ ≤ 2*z^66000 := by
      have := Nat.pow_le_pow_right h.pos (by decide : 16 ≤ 66000)
      omega
    _ ≤ z^66001 := scaled_height h.pos h.two (by decide)
    _ < z^99999 := Nat.pow_lt_pow_right h.two (by decide)
    _ ≤ _ := hr.lower
  refine ⟨hl,?_⟩
  change (z^66000+z^16)*B+32*B ≤ H
  rw [← Nat.add_mul,h.side]
  have hb : B ≤ z := by have := h.small_drift; omega
  have hw : z^66000+z^16+32 ≤ z^100003 := calc
    _ ≤ 2*z^100002 := by
      have := hr.upper
      have := (Nat.le_self_pow (by decide : 100002 ≠ 0) z)
      have := h.size
      omega
    _ ≤ z^100003 := scaled_height h.pos h.two (by decide)
  refine (Nat.mul_le_mul hw hb).trans ?_
  rw [← pow_succ]
  exact Nat.pow_le_pow_right h.pos (by have := h.high; omega)

theorem base : Base h.layout g M (z^66000) (z^16) (1/z:ℝ) :=
  ⟨h.radix,h.pad,one_div_pos.mpr h.realpos,h.tiny,h.tests,h.crowded hr,h.range hr,
    pow_pos h.pos _,h.price⟩

end Sizing
end Schedule
end Mott
