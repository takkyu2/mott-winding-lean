module

public import Mott.CutScale

/-! # Paying the insertion price with the number of large boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter
open BoxGrid
namespace Atlas

variable {b g u z H N M : ℕ} {σ : ℝ} {ℓ : Layout H}
variable {q D ε r : ℝ}

set_option exponentiation.threshold 4096
namespace Climb
variable (h : Climb ℓ g u z L)
include h

theorem boxes :
    ((2:ℝ)^(z^206))^8 ≤ Fintype.card (ℓ.Index (212*u)) := by
  have hp := h.pos
  have hn : ((2:ℝ)^(z^206))^9 ≤ L := by
    rw [← pow_mul,Nat.mul_comm]
    refine le_trans ?_ (by exact_mod_cast h.low : (2:ℝ)^(z^208) ≤ L)
    exact pow_le_pow_right₀ (by norm_num)
      (scaled_height hp (by have := h.ten; omega) (by decide))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(z^206))
  rw [← pow_succ]
  refine hn.trans ((le_self_pow₀ h.origin (by decide : 3 ≠ 0)).trans ?_)
  rw [← Nat.cast_pow]
  exact h.cost_order.trans (mul_le_mul_of_nonneg_left (h.polynomial (by omega) (by decide))
    (by positivity))

theorem random_price :
    8*((2:ℝ)^(z^206))^4*z^4 ≤ (1/(z:ℝ)^30)^2*Fintype.card (ℓ.Index (212*u)) := by
  have hp := h.realpos
  let X := (2:ℝ)^(z^206)
  have he : (z:ℝ)^65 ≤ X := h.polynomial (by omega) (by decide)
  have hh : (8:ℝ) ≤ z := by linarith only [h.large]
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (z:ℝ)*X^4*z^4*(z^30)^2 := by unfold X; gcongr
    _ = X^4*(z:ℝ)^65 := by ring
    _ ≤ X^4*X := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ X^8 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide)
    _ ≤ _ := h.boxes

theorem divider :
    ((2:ℝ)^(z^71))^2 * (z:ℝ)^705 ≤ (2:ℝ)^(z^160) := by
  have hh := h.polynomial (by omega : 705 ≤ 10000+1000*g) (by decide : 2 ≤ 71)
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  rw [← pow_succ,← pow_mul,Nat.mul_comm]
  exact pow_le_pow_right₀ (by norm_num)
    (scaled_height h.pos (by have := h.ten; omega) (by decide))

theorem changed :
    16*((2:ℝ)^(z^71))^2*z^4*↑(L^3:ℕ) ≤
      (1/(z:ℝ)^30)^2*Fintype.card (ℓ.Index (212*u)) * 2^(z^160) := by
  have hp := h.realpos
  let U := (2:ℝ)^(z^71)
  let W := (Fintype.card (ℓ.Index (212*u)):ℝ)
  have hh : (16:ℝ) ≤ z := by linarith only [h.large]
  rw [div_pow,one_pow,one_div,mul_assoc _ (Fintype.card _:ℝ),← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ (z:ℝ)*U^2*z^4*(W*z^640)*(z^30)^2 := by
      have hc := h.cost_order
      unfold W U; gcongr
    _ = W*(U^2*(z:ℝ)^705) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.divider (by unfold W; positivity)

theorem funding :
    Funding (Fintype.card (ℓ.Index (212*u))) (L^3) (2^(z^206)) z (1/(z:ℝ)^30)
      (2^(z^71)) (2^(z^160)) := by
  exact ⟨by positivity,by positivity,
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right h.pos (by decide)),
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right h.pos (by decide)),
    one_le_pow₀ (by norm_num),h.random_price,h.changed⟩

end Climb
end Atlas
end Mott
