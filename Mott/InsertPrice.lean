module

public import Mott.FinancialScale

/-! # Even for a fixed very small hopping rate the inverse path price is subextensive -/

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
variable (e : ClimbExtra ℓ N M z D ε r)

theorem length : 6*ℓ.sideAt (204*u) ≤ z^205 := by
  rw [h.extent,← Nat.mul_assoc]
  exact scaled_height h.pos (by have := h.frame; omega) (by decide)

theorem length_real : (↑(6*ℓ.sideAt (204*u):ℕ):ℝ) ≤ (z:ℝ)^205 := by
  exact_mod_cast h.length

theorem exponent : 1+1025*(2*(6*ℓ.sideAt (204*u))) ≤ z^205 := by
  have he := h.frame
  have hp := ℓ.width
  have hz := h.pos
  have ha : 1 ≤ z^204 := pow_pos hz _
  rw [h.extent,pow_succ' z 204]
  linarith only [ha,Nat.mul_le_mul_right (z^204) (by omega : 1 + 1025*(2*(6*H)) ≤ z)]

theorem price_power : (z:ℝ) * (z^1025:ℝ)^(2*(6*ℓ.sideAt (204*u))) ≤ 2^(z^206) := by
  rw [← pow_mul,← pow_succ',Nat.add_comm]
  refine le_trans (pow_le_pow_right₀ h.one h.exponent) ?_
  have hh : (z:ℝ) ≤ 2^z := by exact_mod_cast below_binary z
  refine (pow_le_pow_left₀ (by positivity) hh _).trans_eq ?_
  rw [← pow_mul,← pow_succ']

theorem narrow :
    2*(1/(z:ℝ)^1024) * ↑(6*ℓ.sideAt (204*u):ℕ) * ↑(ℓ.sideAt (212*u)^3:ℕ) ≤ 1 := by
  rw [Nat.cast_pow]
  have hp := h.realpos
  have ha : (2:ℝ) ≤ z := by linarith only [h.large]
  have hh := h.cluster_size
  have hl := h.length_real
  calc
    _ ≤ (z:ℝ)*(1/(z:ℝ)^1024)*z^205*z^639 := by gcongr
    _ = (z:ℝ)^845*(1/(z:ℝ)^1024) := by ring
    _ ≤ _ := by
      simpa using small_product h.one (le_refl ((z:ℝ)^845))
        (by decide : 845+0 ≤ 1024)

include e

theorem path_price :
    Real.exp 6 / ((1/(z:ℝ)^1024)*r)^(2*(6*ℓ.sideAt (204*u))) ≤ 2^(z^206) := by
  have hp := h.realpos
  have hr := e.rate
  have hm : ((1/(z:ℝ)^1024)*r)⁻¹ ≤ (z:ℝ)^1025 := by
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    calc
      _ = 1/(z:ℝ)^1024*(1/z)*z^1025 := by field_simp
      _ ≤ _ := by have := e.back; gcongr
  rw [div_eq_mul_inv,← inv_pow]
  exact (mul_le_mul e.weight (pow_le_pow_left₀ (by positivity) hm _)
    (by positivity) hp.le).trans h.price_power

theorem loss :
    (z:ℝ)^2 * ((hopCost+1) * (2*(1/(z:ℝ)^1024)*↑(6*ℓ.sideAt (204*u):ℕ)) *
        (↑(L^3:ℕ):ℝ)) ≤ 1/(z:ℝ)^30 * Fintype.card (ℓ.Index (212*u)) := by
  let W := (Fintype.card (ℓ.Index (212*u)):ℝ)
  have hp := h.realpos
  have hh := e.hops
  have hc := h.cost_order
  have hl := h.length_real
  have ht : (2:ℝ) ≤ z := by linarith only [h.large]
  have hn := hopCost_pos
  calc
    _ ≤ (z:ℝ)^2 * (z * (z * (1/(z:ℝ)^1024)*z^205) * (W*z^640)) := by unfold W; gcongr
    _ = ((z:ℝ)^849 * (1/(z:ℝ)^1024))*W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (small_product h.one le_rfl (by decide))
      (by unfold W; positivity)

theorem insert :
    InsertTime (Fintype.card (ℓ.Index (212*u))) (L^3) (6*ℓ.sideAt (204*u))
      (ℓ.sideAt (212*u)^3) r (1/(z:ℝ)^1024) (2^(z^206)) z (1/(z:ℝ)^30) := by
  have hp := h.realpos
  have hh := ℓ.side_pos (212*u)
  refine ⟨pow_pos hh _,e.rate,by positivity,h.path_price e,?_,h.narrow,h.one,
    by positivity,h.loss e⟩
  exact (mul_le_of_le_one_right (by positivity) e.bound).trans (by
    simpa using small_sum h.one (by linarith only [h.large] : (2:ℝ) ≤ z) (by decide : 0 < 1024))

end Climb
end Atlas
end Mott
