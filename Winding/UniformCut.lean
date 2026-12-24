module

public import Winding.Volume
public import Winding.PairFunding
public import Winding.HybridPrice

/-! # Dense single cycle with box size independent of the hopping ratio -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

variable {J k m : ℕ} {dt v : ℝ} [NeZero L] {P : MeshLaw (L^3) J (cubicRates L r) v dt}

theorem uniform_cuts (h : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z D ε 1)
    (P : MeshLaw (L^3) J (cubicRates L r) v dt)
    (hr : 0 < r) (hs : r ≤ 1) (hv : Economy.Light L r dt) (hβ : 1 ≤ dt*J*r^2)
    (hu : dt ≤ 1/(z:ℝ)^1024)
    (hk : 0 < k) (hm : 0 < m)
    (hk' : ((L^3:ℕ):ℝ) ≤ k*2^(z^71)) (hm' : ((L^3:ℕ):ℝ) ≤ m*2^(z^206))
    (hV : m*2^(z^160) ≤ ((L^3:ℕ):ℝ)) :
    TwoCuts P (ℓ.Index (212*u)) (6*ℓ.sideAt (204*u)) (ℓ.sideAt (212*u)^3) k m
      r z (1/(z:ℝ)^30) (1/(z:ℝ)^30) (1/(z:ℝ)^24) := by
  have hp := h.realpos
  rcases le_total (1/(z:ℝ)^512) r with he|he
  · obtain ⟨ho⟩ := h.funding.compare (Uniform.ordinary_budget h e hr hs he)
      P.positive hu P.span hk hm hk' hm' hV (by positivity) h.normalized_error
    exact ordinary_cuts P ho
  have ht : r^2 ≤ 1/(z:ℝ)^1024 := by
    refine (pow_le_pow_left₀ hr.le he 2).trans_eq ?_
    rw [div_pow,one_pow,← pow_mul]
  have hh : 1/(z:ℝ)^1024 ≤ 1 := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ h.one)
    |>.trans_eq (by norm_num)
  exact Exchange.paired_cuts P hr hv hβ h.funding (by positivity) hh ht (hu.trans hh)
    h.one (by positivity) (Uniform.paired_width h) (Uniform.paired_budget h)
    (Uniform.paired_loss h) hk hm hk' hm' hV (by positivity) h.normalized_error

set_option maxHeartbeats 800000 in
theorem dense_uniform (h : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z D ε 1)
    (R : Markers H M (coverCost ℓ.b) ζ) (hk : R.K ≤ z) (ht : 1024*ε ≤ ζ) (hz : ζ < 1)
    (hd : 2/R.b ≤ z) (hx : 2/R.x ≤ z)
    (B : Panel ℓ N M C S ε (D*(L:ℝ)^2) P.law) (hL : 3 ≤ L) (hu : dt ≤ 1/(z:ℝ)^1024)
    (hr : 0 < r) (hs : r ≤ 1) (hv : Economy.Light L r dt) (hβ : 1 ≤ dt*J*r^2) :
    ∃ a : Fin (L^3), R.b/R.K ≤ P.law.eval (oneBox ζ (ℓ.area L (212*u)) a) := by
  have hp := h.realpos
  have U := h.cuts e
  obtain ⟨t₁,ht₁,hv₁,hw₁,he₁⟩ := threshold P.law P.total Prod.snd U.number U.fits₁
  obtain ⟨t₂,ht₂,hv₂,hw₂,he₂⟩ := threshold P.law P.total Prod.snd U.number U.fits₂
  have he := uniform_cuts h e P hr hs hv hβ hu ht₁ ht₂
    (le_trans (by exact_mod_cast hw₁) (mul_le_mul_of_nonneg_left U.first (Nat.cast_nonneg _)))
    (le_trans (by exact_mod_cast hw₂) (mul_le_mul_of_nonneg_left U.second (Nat.cast_nonneg _)))
    (le_trans (mul_le_mul_of_nonneg_left U.lower (Nat.cast_nonneg _)) (by exact_mod_cast hv₂))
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
  exact prize B hL U.positive.le U.covers (h.quality e) he
    (by positivity) h.variation (U.tight he₁) (U.tight he₂) (U.paid ht₁ hv₁)
    R.short hy hb.1 hb.2 R.count R.threshold.le hl hz R.valid hh (marker_fees h e R hk ht)

end Mott.Wind
