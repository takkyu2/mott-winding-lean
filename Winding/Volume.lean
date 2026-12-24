module

public import Winding.Choice

/-! # The scales of the physical cut leave room for any fixed number of markers -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

theorem at_cut (h : Climb ℓ g u z L) {t : ℕ} (hK : K ≤ z) (ht : 0 < t)
    (hc : t * 2^(z^70) ≤ L^3) :
    (K:ℝ) ≤ ((L^3:ℕ):ℝ)/t ∧
      ℓ.factor (212*u) (204*u) * ((K:ℝ)*t/ℓ.space) ≤ 1/(z:ℝ)^30 := by
  have hp := h.realpos
  have hn : (t:ℝ)*2^(z^70) ≤ ((L^3:ℕ):ℝ) := by exact_mod_cast hc
  have hi : (K:ℝ) ≤ z := Nat.cast_le.mpr hK
  constructor
  · rw [le_div_iff₀ (by positivity),mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (hi.trans ?_) (Nat.cast_nonneg _)) hn
    simpa using h.polynomial (by omega : 1 ≤ 10000+1000*g) (by decide : 2 ≤ 70)
  rw [h.factor,one_div,← mul_div_assoc,div_le_iff₀ ℓ.space_pos,inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(z^70) by positivity)
  calc
    _ = (z:ℝ)^24*K*z^30*(t*2^(z^70)) := by ring
    _ ≤ (z:ℝ)^24*z*z^30*(z*ℓ.space) :=
      mul_le_mul (by gcongr) (hn.trans (h.mass.trans
        (mul_le_mul_of_nonneg_right h.cover ℓ.space_pos.le))) (by positivity) (by positivity)
    _ = ℓ.space * (z:ℝ)^56 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.polynomial (by omega) (by decide)) ℓ.space_pos.le

variable {J : ℕ} {dt v : ℝ} [NeZero L] {P : MeshLaw (L^3) J (cubicRates L r) v dt}

set_option maxHeartbeats 800000 in
theorem dense_cut (h : Climb ℓ g u z L) (e : ClimbExtra ℓ N M z D ε r)
    (R : Markers H M (coverCost ℓ.b) ζ) (hk : R.K ≤ z) (ht : 1024*ε ≤ ζ) (hz : ζ < 1)
    (hd : 2/R.b ≤ z) (hx : 2/R.x ≤ z)
    (B : Panel ℓ N M C S ε (D*(L:ℝ)^2) P.law) (hL : 3 ≤ L) (hu : dt ≤ 1/(z:ℝ)^1024) :
    ∃ a : Fin (L^3), R.b/R.K ≤ P.law.eval (oneBox ζ (ℓ.area L (212*u)) a) := by
  have hp := h.realpos
  have U := h.cuts e
  obtain ⟨t₁,ht₁,hv₁,hw₁,he₁⟩ := threshold P.law P.total Prod.snd U.number U.fits₁
  obtain ⟨t₂,ht₂,hv₂,hw₂,he₂⟩ := threshold P.law P.total Prod.snd U.number U.fits₂
  obtain ⟨he⟩ := h.funding.compare (h.insert e) P.positive hu P.span ht₁ ht₂
    (le_trans (by exact_mod_cast hw₁) (mul_le_mul_of_nonneg_left U.first (Nat.cast_nonneg _)))
    (le_trans (by exact_mod_cast hw₂) (mul_le_mul_of_nonneg_left U.second (Nat.cast_nonneg _)))
    (le_trans (mul_le_mul_of_nonneg_left U.lower (Nat.cast_nonneg _)) (by exact_mod_cast hv₂))
    (by positivity) h.normalized_error
  have hb := at_cut h hk ht₁ hv₁
  have hl : 0 < ζ := lt_of_lt_of_le (mul_pos (by norm_num) e.grant) ht
  have hy : R.x * ((L^3:ℕ):ℝ) ≥ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ R.pos).mp (hx.trans (h.ratio.trans (by
      rw [Nat.cast_pow]
      exact le_self_pow₀ h.origin (by decide))))
  have hh : 2*(1/(z:ℝ)^30) ≤ R.b := by
    have hh := (div_le_comm₀ R.amount hp).mp hd
    rw [← mul_div_assoc,mul_one]
    exact (div_le_div_of_nonneg_left zero_le_two hp (le_self_pow₀ h.one (by decide))).trans hh
  exact prize B hL U.positive.le U.covers (h.quality e) (ordinary_cuts P he)
    (by positivity) h.variation (U.tight he₁) (U.tight he₂) (U.paid ht₁ hv₁)
    R.short hy hb.1 hb.2 R.count R.threshold.le hl hz R.valid hh (marker_fees h e R hk ht)

end Mott.Wind
