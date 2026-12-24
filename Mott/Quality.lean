module

public import Mott.RiskScale

/-! # All density, threshold-independent short arc, and discarding estimates -/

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

theorem neighbors :
    ℓ.bulk (90*u) (z^76) / (ℓ.sideAt (204*u):ℝ)^3 ≤ 1/(z:ℝ)^31 := by
  have hp := h.realpos
  have hh := ℓ.width
  have hm : (z:ℝ)^612 ≤ (ℓ.sideAt (204*u):ℝ)^3 := by
    rw [h.extent,Nat.cast_mul,Nat.cast_pow,show 612 = 204*3 from rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hh)) _
  rw [← mul_one_div]
  exact small_mul h.one (Nat.cast_nonneg _) h.bulk_le
    (one_div_le_one_div_of_le (by positivity) hm) (by decide)

include e

theorem paid : ℓ.cost*2 ≤ (↑(z^76:ℕ):ℝ)*(1/(z:ℝ)^36)^2 := by
  have hp := h.realpos
  have he : (↑(z^76:ℕ):ℝ)*(1/(z:ℝ)^36)^2 = (z:ℝ)^4 := by
    rw [Nat.cast_pow,div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,
      div_eq_iff (by positivity),← pow_add]
  rw [he]
  calc
    _ ≤ (z:ℝ) * z := mul_le_mul e.travel (by linarith only [h.large]) zero_le_two hp.le
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.one (by decide)

theorem poor :
    ℓ.factor (212*u) (204*u) * ℓ.risk (204*u) (D*(L:ℝ)^2) (ε^15) +
      ((ℓ.b:ℝ)^6*ε)^(2^(204*u)) +
      z * (ℓ.factor (212*u) (204*u) * (1/(z:ℝ)^60)) ≤ 1/(z:ℝ)^30 := by
  rw [h.factor]
  have hp := e.grant
  have hr := small_mul h.one (by positivity : 0 ≤ (z:ℝ)^24) le_rfl (h.chain e (by omega :
    2*u ≤ 204*u)) (by decide : 24+31 ≤ 1999)
  have ht := (h.local_error (by positivity) e.tests (by omega : 2*u ≤ 204*u)).trans
    (small_weaken h.one (by decide : 31 ≤ 2000))
  have hu : (z:ℝ) * (z^24 * (1/(z:ℝ)^60)) ≤ 1/(z:ℝ)^31 := by
    rw [← mul_assoc,← pow_succ']
    exact small_product h.one le_rfl (by decide)
  refine le_trans ?_ (small_sum h.one (by linarith only [h.large] : (3:ℝ) ≤ z)
    (by decide : 30 < 31))
  linarith only [hr,ht,hu]

theorem arcs :
    1/(z:ℝ)^36 + ℓ.noise (90*u) (z^76) (ε^15) +
      ℓ.bulk (90*u) (z^76) / (ℓ.sideAt (204*u):ℝ)^3 +
      ℓ.factor (212*u) (204*u) * (ℓ.fringe (90*u) (z^76) +
        ℓ.bulk (90*u) (z^76) * ℓ.risk (90*u) (D*(L:ℝ)^2) (ε^15)) +
      ℓ.factor (212*u) (204*u) * (1/(z:ℝ)^60) ≤ 1/(z:ℝ)^30 := by
  rw [h.factor,mul_add]
  have ha := small_weaken h.one (by decide : 31 ≤ 36)
  have hb := (h.noise_le e).trans (small_weaken h.one (by decide : 31 ≤ 1400))
  have hc := small_mul h.one (by positivity : 0 ≤ (z:ℝ)^24) le_rfl h.fringe_le
    (by decide : 24+31 ≤ 2000)
  have hd := small_mul h.one (Nat.cast_nonneg _) h.bulk_le
    (h.chain e (by omega : 2*u ≤ 90*u)) (by decide : 507+55 ≤ 1999)
  have he := small_mul h.one (by positivity : 0 ≤ (z:ℝ)^24) le_rfl hd
    (by decide : 24+31 ≤ 55)
  have hf := small_product h.one (le_refl ((z:ℝ)^24)) (by decide : 24+31 ≤ 60)
  refine le_trans ?_ (small_sum h.one (by linarith only [h.large] : (6:ℝ) ≤ z)
    (by decide : 30 < 31))
  refine (add_le_add (add_le_add (add_le_add (add_le_add ha hb) h.neighbors)
    (add_le_add hc he)) hf).trans_eq ?_
  ring

theorem quality :
    Quality ℓ (212*u) (142*u) (204*u) (90*u) (z^76) ε (D*(L:ℝ)^2)
      z (1/(z:ℝ)^30) (1/(z:ℝ)^36) (1/(z:ℝ)^60) := by
  have hp := h.pos
  exact ⟨h.strata,by omega,h.small_depth,h.adjacent,h.representative,h.rings,
    by positivity,by positivity,h.paid e,h.discard e,h.scarce e,h.poor e,h.arcs e⟩

end Climb
end Atlas
end Mott
