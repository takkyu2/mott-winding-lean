module

public import Mott.Gather

/-! # From the microscopic comparison estimates to a macroscopic real cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ}

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero p]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
namespace Atlas
variable {Y : Weighted (Tip (Site L) p)} {D : ℝ}
variable {t i l J t₁ t₂ : ℕ} {c Z ξ δ η α ρ : ℝ}
variable {dt dx : ℝ}

def gainFraction (H M : ℕ) (c : ℝ) := 1/(8*c*absorberFactor H M)

theorem gainFraction_pos (hH : 0 < H) (M : ℕ) (hc : 0 < c) : 0 < gainFraction H M c := by
  have := absorberFactor_pos hH M
  unfold gainFraction; positivity

theorem Panel.gain (P : MeshLaw p J (cubicRates L r) h dt)
    (B : Panel ℓ N M C S ε D P.law) (hL : 3 ≤ L)
    (hc : 0 < c) (hp : (p:ℝ) ≤ c*ℓ.space)
    (hq : Quality ℓ l j k i m ε D Z ξ δ ρ)
    (he : Comparison (Fintype.card (ℓ.Index l)) p J (6*ℓ.sideAt k) (ℓ.sideAt l ^ 3)
      t₁ t₂ dt r Z ξ dx η)
    (ha : 0 ≤ α) (hη : 12*Z^2*η ≤ α^2) (hα : η/2 + 16*(ℓ.b^(l-k):ℕ)*α ≤ 1/16)
    (ht : Tight ℓ P.law l k t₁ ξ) (ht' : Tight ℓ P.law l k t₂ ξ)
    (hr : rush ℓ N M t₁ / ℓ.space ≤ ρ) :
    (gainFraction H M c)^2 ≤ P.law.eval (fun q => pair q.2) + 1 / (p:ℝ) := by
  have hn : 2 ≤ p := by rw [P.filling,site_card]; have := Nat.pow_le_pow_left hL 3; omega
  refine pair_from_meetings P.law P.total hn hc (absorberFactor_pos ℓ.width M)
    t₁ (ℓ.area L l) ?_ ((B.meetings_le hq.strata t₁ hc.le hp).trans
      (add_le_add_left hq.discard _))
  have hl := hq.strata.fits
  exact large_mass P (B.zone.linked hL hl hq.small r)
    (B.checks hq (zero_lt_one.trans_le he.scale) ht ht' hr) he hq.adjacent ha hη
    (Layout.area_mosaic L hq.small ℓ) hα
    ((B.scarce hl t₁).trans ((add_le_add_right hr _).trans hq.scarce))

end Atlas

omit [NeZero L] [NeZero p] in
theorem MeshLaw.center_pair
    (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ))) :
    P.law.eval (fun q => pair q.2) =
      pairTrace (mesh p (m+1) (n+1) 0 w (cubicRates L r)) /
      symTrace (mesh p (m+1) (n+1) 0 w (cubicRates L r)) := by
  rw [P.histories_pair (le_refl p),reel_pair (le_refl p),reel_pair (le_refl p),
    ← canonW_total (le_refl p),← canonW_total (le_refl p)]
  simp only [canon_shift P.filling _ 0 h]

end Mott
