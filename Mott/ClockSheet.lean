module

public import Mott.ClockBase

/-! # Clock length, backward escape and synchronization of the row cuts -/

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

theorem starts : 0 < R*z^20 := Nat.mul_pos h.rate (pow_pos h.pos _)

theorem buffer : 2*(z^16*B+32*B) ≤ R*z^20 := by
  rw [h.speed]
  calc
    _ = R*(512*(z^16+32)) := by ring
    _ ≤ R*(1024*z^16) := Nat.mul_le_mul_left _ (by
      have := Nat.le_self_pow (by decide : 16 ≠ 0) z; have := h.size; omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (scaled_height h.pos (by have := h.size; omega) (by decide))

theorem steps : budget (R*z^20) (1024*t) ≤ z^32789 := by
  have he : ((2:ℕ)^32)^(1024*t) = z^32768 := by
    rw [h.power,← pow_mul,← pow_mul]
    congr 1; omega
  rw [budget,he]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.small_span)).trans_eq ?_
  rw [← pow_succ',← pow_add]

theorem width : 4*(2^25*budget (R*z^20) (1024*t)) < H := by
  rw [h.side,← Nat.mul_assoc]
  have he : 4*2^25 ≤ z := by
    rw [h.power,show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := h.long; omega)
  refine lt_of_le_of_lt (Nat.mul_le_mul he h.steps) ?_
  rw [← pow_succ']
  exact Nat.pow_lt_pow_right h.two (by have := h.high; omega)

theorem length : horizon (R*z^20) (1024*t) ≤ z^66000 := by
  refine (horizon_le _ _).trans ((Nat.pow_le_pow_left h.steps _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right h.pos (by decide)

theorem escape : (63/64:ℝ)^(1024*t) ≤ (1/z:ℝ)^6 := by
  have ht : (63/64:ℝ)^64 ≤ 1/2 := by norm_num
  rw [show 1024*t = 64*(t*16) by ring,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ht _).trans ?_
  rw [h.power,Nat.cast_pow,Nat.cast_ofNat,pow_mul,div_pow,one_pow]
  exact pow_le_pow_of_le_one (by positivity) (by
    exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans_eq
      (one_div_one (G := ℝ))) (by decide)

theorem risk (hr : Rows z M) : (M+1:ℝ)*(1/(z:ℝ)^140000) ≤ (1/z:ℝ)^32768 := by
  rw [show 1/(z:ℝ)^140000 = (1/(z:ℝ))^140000 by rw [div_pow,one_pow]]
  exact charge_power h.one (by exact_mod_cast hr.upper : (M+1:ℝ) ≤ (z:ℝ)^100002) (by decide)

theorem sheet (hr : Rows z M) {N u : ℕ} (hn : N+1 = R*u) :
    Sheet h.layout N M R u (R*z^20) (1024*t) (z^66000) (z^16)
      (1/(z:ℝ)^140000) (1/(z:ℝ)) := by
  have he : horizon (R*z^20) (1024*t)*u ≤ z^66000*(N+1) :=
    Nat.mul_le_mul h.length (by rw [hn]; exact Nat.le_mul_of_pos_left _ h.rate)
  have hh := (h.range hr).short
  refine ⟨⟨hn,he.trans (Nat.mul_le_mul_right _ (by omega))⟩,h.speed,h.starts,
    h.buffer,h.width,he,?_,h.risk hr,h.escape⟩
  exact ⟨z^20,by rw [hn]; ring⟩

end Sizing
end Schedule
end Mott
