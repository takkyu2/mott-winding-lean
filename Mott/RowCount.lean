module

public import Mott.Sizing

/-! # Rounding the number of entire rows at every sufficiently large exchange time -/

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

structure Rows (z M : ℕ) : Prop where
  lower : z^99999 ≤ M+1
  upper : M+1 ≤ z^100002

theorem scale_time {A : ℕ} (ha : 0 < A) (T : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∃ t : ℕ, T ≤ t ∧
      ((2:ℝ)^t)^A ≤ s ∧ s ≤ ((2:ℝ)^t)^(A+1) := by
  let x := (2:ℝ)^A
  have hx : 1 < x := one_lt_pow₀ (by norm_num) ha.ne'
  filter_upwards [eventually_ge_atTop (x^(A+T))] with s hs
  obtain ⟨t,hl,hu⟩ := exists_nat_pow_near ((one_le_pow₀ hx.le).trans hs) hx
  have ht : A+T < t+1 := by
    by_contra! he
    exact (hs.trans_lt hu).not_ge (pow_le_pow_right₀ hx.le he)
  unfold x at hl hu
  rw [← pow_mul,Nat.mul_comm] at hl
  rw [← pow_mul] at hu
  refine ⟨t,by omega,by rwa [← pow_mul],hu.le.trans ?_⟩
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith only [ht])

theorem round_rows (hr : 0 < R) (hs : (R:ℝ) ≤ s) :
    ∃ M : ℕ, s ≤ (↑((M+1)*R:ℕ):ℝ) ∧ (↑((M+1)*R:ℕ):ℝ) ≤ 2*s := by
  have hh : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hp : 0 < s / R := div_pos (hh.trans_le hs) hh
  have hh' := Nat.le_ceil (s/R)
  have he := Nat.ceil_lt_add_one hp.le
  obtain ⟨M,hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.cast_pos.mp (hp.trans_le hh')).ne'
  rw [hm] at he hh'
  refine ⟨M,?_⟩
  rw [Nat.cast_mul]
  have h₁ := (div_le_iff₀ hh).mp hh'
  have h₂ := mul_lt_mul_of_pos_right he hh
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at h₂
  exact ⟨h₁,by linarith only [h₂,hs]⟩

namespace Sizing
variable (h : Sizing b g K t v z H R B σ)
include h

theorem count_rows (hl : (z:ℝ)^100000 ≤ s) (hu : s ≤ (z:ℝ)^100001) :
    ∃ M : ℕ, Rows z M ∧ (↑((M+1)*R:ℕ):ℝ) ≤ 2*s ∧ s ≤ 2*↑((M+1)*R:ℕ) := by
  have hs : (R:ℝ) ≤ s := (Nat.cast_le.mpr h.small_span).trans
    ((le_self_pow₀ h.one (by decide : 100000 ≠ 0)).trans hl)
  obtain ⟨M,h₁,h₂⟩ := round_rows h.rate hs
  refine ⟨M,⟨?_,?_⟩,h₂,h₁.trans (by linarith only [Nat.cast_nonneg (α := ℝ) ((M+1)*R)])⟩
  · have he : z^100000 ≤ (M+1)*R := by exact_mod_cast hl.trans h₁
    rw [show z^100000 = z^99999*z from pow_succ _ 99999] at he
    exact Nat.le_of_mul_le_mul_right
      (he.trans (Nat.mul_le_mul_left _ h.small_span)) h.pos
  have he : (M+1)*R ≤ z*z^100001 := by
    have hh := h₂.trans (mul_le_mul (by linarith only [h.large] : (2:ℝ) ≤ z)
      hu ((Nat.cast_nonneg _).trans hs) h.realpos.le)
    exact_mod_cast hh
  rw [show z^100002 = z*z^100001 from pow_succ' _ 100001]
  exact (Nat.le_mul_of_pos_right _ h.rate).trans he

end Sizing
end Schedule
end Mott
