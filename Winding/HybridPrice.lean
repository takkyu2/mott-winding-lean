module

public import Mott.InsertPrice

/-! # One common budget for the two regimes of the hopping rate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

namespace Uniform
variable (h : Climb ℓ g u z L)
include h

theorem power_margin : 1+1536*(2*(6*ℓ.sideAt (204*u))) ≤ z^205 := by
  have he := h.frame
  have hp := ℓ.width
  have hz := h.pos
  have ha : 1 ≤ z^204 := pow_pos hz _
  rw [h.extent,pow_succ' z 204]
  linarith only [ha,Nat.mul_le_mul_right (z^204) (by omega : 1 + 1536*(2*(6*H)) ≤ z)]

theorem budget : (z:ℝ) * (z^1536:ℝ)^(2*(6*ℓ.sideAt (204*u))) ≤ 2^(z^206) := by
  rw [← pow_mul,← pow_succ',Nat.add_comm]
  refine le_trans (pow_le_pow_right₀ h.one (power_margin h)) ?_
  have hh : (z:ℝ) ≤ 2^z := by exact_mod_cast below_binary z
  refine (pow_le_pow_left₀ (by positivity) hh _).trans_eq ?_
  rw [← pow_mul,← pow_succ']

theorem ratio (hr : 1/(z:ℝ)^512 ≤ r) :
    ((1/(z:ℝ)^1024)*r)⁻¹ ≤ (z:ℝ)^1536 := by
  have hp := h.realpos
  have ht : 0 < r := lt_of_lt_of_le (by positivity) hr
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  calc
    _ = 1/(z:ℝ)^1024*(1/z^512)*z^1536 := by field_simp
    _ ≤ _ := by gcongr

theorem paired_budget :
    (((1/(z:ℝ)^1024)/128)^(2*(6*ℓ.sideAt (204*u))))⁻¹ ≤ 2^(z^206) := by
  have hp := h.realpos
  have he : 128 ≤ (z:ℝ)^512 := le_trans
    (by linarith only [h.large] : (128:ℝ) ≤ z) (le_self_pow₀ h.one (by decide))
  have hh := ratio h (one_div_le_one_div_of_le (by norm_num) he)
  rw [← inv_pow]
  rw [mul_one_div] at hh
  exact (pow_le_pow_left₀ (by positivity) hh _).trans
    ((le_mul_of_one_le_left (by positivity) h.one).trans (budget h))

theorem ordinary_budget {r' : ℝ} (e : ClimbExtra ℓ N M z D ε r')
    (hr : 0 < r) (hb : r ≤ 1) (ht : 1/(z:ℝ)^512 ≤ r) :
    InsertTime (Fintype.card (ℓ.Index (212*u))) (L^3) (6*ℓ.sideAt (204*u))
      (ℓ.sideAt (212*u)^3) r (1/(z:ℝ)^1024) (2^(z^206)) z (1/(z:ℝ)^30) := by
  have hp := h.realpos
  have hh := ℓ.side_pos (212*u)
  refine ⟨pow_pos hh _,hr,by positivity,?_,?_,h.narrow,h.one,by positivity,h.loss e⟩
  · rw [div_eq_mul_inv,← inv_pow]
    exact (mul_le_mul e.weight (pow_le_pow_left₀ (by positivity) (ratio h ht) _)
      (by positivity) hp.le).trans (budget h)
  exact (mul_le_of_le_one_right (by positivity) hb).trans (by
    simpa using small_sum h.one (by linarith only [h.large] : (2:ℝ) ≤ z) (by decide : 0 < 1024))

theorem more_length : (↑(6*ℓ.sideAt (204*u):ℕ):ℝ)+1 ≤ (z:ℝ)^206 := by
  have he := scaled_height h.pos (d := 205) (by have := h.ten; omega : 2 ≤ z) (by decide : 205 < 206)
  have hh : 1 ≤ (z:ℝ)^205 := one_le_pow₀ h.one
  have hx : 2*(z:ℝ)^205 ≤ z^206 := by exact_mod_cast he
  linarith only [hh,hx,h.length_real]

theorem paired_width :
    16 * (↑(6*ℓ.sideAt (204*u):ℕ)+1) * (1/(z:ℝ)^1024) ≤ 1 := by
  have hp := h.realpos
  have hn := more_length h
  have hc : (16:ℝ) ≤ z := by linarith only [h.large]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hn (by positivity) hp.le) (by positivity)) ?_
  rw [← pow_succ']
  simpa using small_product h.one (le_refl ((z:ℝ)^207)) (by decide : 207+0 ≤ 1024)

theorem paired_loss :
    (z:ℝ)^2 * (400000 * (↑(6*ℓ.sideAt (204*u):ℕ)+1) * (1/(z:ℝ)^1024) *
        (↑(L^3:ℕ):ℝ)) ≤ 1/(z:ℝ)^30 * Fintype.card (ℓ.Index (212*u)) := by
  let W := (Fintype.card (ℓ.Index (212*u)):ℝ)
  have hp := h.realpos
  have hh : (400000:ℝ) ≤ (z:ℝ)^2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num) h.large 2]
  have hc := h.cost_order
  have hl := more_length h
  calc
    _ ≤ (z:ℝ)^2 * (z^2*z^206 * (1/(z:ℝ)^1024) * (W*z^640)) := by unfold W; gcongr
    _ = ((z:ℝ)^850 * (1/(z:ℝ)^1024))*W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (small_product h.one le_rfl (by decide))
      (by unfold W; positivity)

end Uniform
end Mott.Wind
