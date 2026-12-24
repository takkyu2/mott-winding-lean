module

public import Winding.DetectDrop
public import Winding.CertTime

/-! # Failure in continuous time forces large resistance on every fine projected mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Recorder Spec
variable {L H m N M d g₀ u₀ z₀ : ℕ} {ξ γ J s r w U t β b v X : ℝ} {ℓ : Layout H}
  {τ : Type} [NeZero L]

omit [NeZero L] in
theorem hit_shift {K : ℕ} (hp : L^3 ≤ K) (n m : ℕ) (h k : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) (ξ v : ℝ) :
    meshHit L K ξ (v * Real.sqrt L) hp n m h hr hw i =
      meshHit L K ξ (v * Real.sqrt L) hp n m k hr hw i := by
  have hs : ∀ z : Film (Site L) K n m,
      canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z =
      canonW (L^3) (cubicRates L r) k (w/((n+1:ℕ):ℝ)) z :=
    canon_shift (site_card L).symm _ _ _ _
  simp only [meshHit,actual_eval]
  simp only [Weighted.eval,Weighted.total,fixedLaw,hs]

omit [NeZero L] in
theorem below_threshold (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hβ : 0 < β)
    (hw : 0 ≤ w) (hw' : ((m+1:ℕ):ℝ)*w = β*U)
    (i : Axis) (hv : 0 < v) (hξ : 0 < ξ) (hb : 0 < b)
    (h : (timedGibbs L U t β).real (macroEvent L ξ (reduction ξ v b) i) < ξ * b / 8) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℝ, meshHit L (L^3) ξ (v * Real.sqrt L) le_rfl n m k
      (div_nonneg ht hu.le) hw i < b := by
  have ha : ¬∃ᶠ n : ℕ in atTop, b ≤ meshHit L (L^3) ξ (v * Real.sqrt L) le_rfl n m 0
      (div_nonneg ht hu.le) hw i :=
    fun he => not_le.mpr h (probability_transfer_often hl hu ht hβ le_rfl m 0 hw hw' i hv hξ hb he)
  rw [not_frequently] at ha
  filter_upwards [ha] with n hn
  intro k
  rw [hit_shift le_rfl n m k 0]
  exact lt_of_not_ge hn

theorem lost_on_mesh [DecidableEq τ] [Fintype τ]
    (hξ : 0 < ξ) (hj : 0 ≤ J) (hγ : 0 < γ)
    (hv : Detect.quantile (ξ/3) (Signal.powerScale ℓ) (γ/8) X v b)
    (T : MeshSize s (t/U) w m) (hL : 3 ≤ L) (i : Axis)
    (hc : Climb ℓ g₀ u₀ z₀ L) (cal : Calendar τ m d) (α : Stamp N M ≃ τ)
    (hu : 0 < U) (ht : 0 < t) (hβ : 0 < β) (he : beta s (t/U) = β*U)
    (h : (timedGibbs L U t β).real
      (macroEvent L (ξ/3) (reduction (ξ/3) v (b*(γ/8))) i) < (ξ/3)*(b*(γ/8))/8)
    (hg : ∀ᶠ n : ℕ in atTop, ∀ k : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L (t/U)) k (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) →
      ∃ a : Fin (L^3), ∃ hk : 2 ≤ L^3, γ/2 ≤ meshFraction α cal hk hL le_rfl P ℓ i a J ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L (t/U)) k (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) →
      ∃ a : Fin (L^3), ∃ hk : 2 ≤ L^3,
        γ/4 < meshLost α cal hk hL le_rfl P ℓ i a J ξ X := by
  have hb := hv.2.1
  have hw : 0 ≤ w := by linarith only [T.lower]
  filter_upwards [hg,below_threshold hL hu ht.le hβ hw (T.length.symm.trans he) i hv.1
    (by positivity) (by positivity) h] with n hn hn'
  intro k P hp
  obtain ⟨a,hk,ha⟩ := hn k P hp
  refine ⟨a,hk,?_⟩
  have hh := (mesh_quantile hc hξ hj hv cal α hk hL le_rfl P T.pos.le hw i a).trans_lt (hn' k)
  have := lt_of_mul_lt_mul_left hh hb.le
  linarith only [this,ha]

end Mott.Wind
