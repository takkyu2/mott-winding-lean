module

public import Winding.One

/-! # A high density cycle on a large box in the physical mesh -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512

variable {H L p N M C S j l k m i : ℕ} [NeZero L] [NeZero p]
  {ε D c r Z ξ η α ρ δ : ℝ} {ℓ : Layout H} {Y : Weighted (Tip (Site L) p)}

variable {J t₁ t₂ : ℕ} {dt h dx : ℝ} {P : MeshLaw p J (cubicRates L r) h dt}
  {u τ b ζ : ℝ} {K : ℕ}

def fees (ℓ : Layout H) (l k K M : ℕ) (c u τ D ε η α ρ : ℝ) :=
  2*η + 16*(ℓ.b^(l-k):ℕ)*(3*α) + 8*(ℓ.risk 0 D (ε^15) + ε + ρ) +
    2*shortCost ℓ K M c u D ε + K*(τ + 16*(ℓ.b^(l-k):ℕ)*α)

theorem prize (B : Panel ℓ N M C S ε D P.law) (hL : 3 ≤ L)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*ℓ.space)
    (hq : Quality ℓ l j k i m ε D Z ξ δ ρ)
    (he : TwoCuts P (ℓ.Index l) (6*ℓ.sideAt k) (ℓ.sideAt l ^ 3)
      t₁ t₂ r Z ξ dx η)
    (ha : 0 ≤ α) (hη : 12*Z^2*η ≤ α^2)
    (ht : Tight ℓ P.law l k t₁ ξ) (ht' : Tight ℓ P.law l k t₂ ξ)
    (hr : rush ℓ N M t₁ / ℓ.space ≤ ρ)
    (hu : u ≤ 1) (hu' : u*p ≥ 2) (hb : (K:ℝ) ≤ (p:ℝ)/t₁)
    (hv : ℓ.factor l k * ((K:ℝ)*t₁ / ℓ.space) ≤ ξ)
    (hK : 0 < K) (hτ : 0 ≤ τ) (hζ : 0 < ζ) (hζ' : ζ < 1)
    (hb' : Allowance K τ b) (hd : 2*dx ≤ b)
    (hf : fees ℓ l k K M c u τ D ε η α ρ ≤ ζ/2) :
    ∃ a : Fin p, b/K ≤ P.law.eval (oneBox ζ (ℓ.area L l) a) := by
  obtain ⟨E,hE,hh⟩ := cover_panel B hL hc hp hq he ha hη ht ht' hr hu hu' hb hv
  have hz := B.zone.linked hL hq.strata.fits hq.small r
  have hn := linked_tests P hz
    (B.checks hq (zero_lt_one.trans_le he.scale) ht ht' hr) he
  obtain ⟨v,hv⟩ := first_share hn he.mono he.scale P.total hq.adjacent ha hη hτ
    (Layout.area_mosaic L hq.small ℓ) (fun _ => boxLaw_total _ _ _) hζ.le hE
  have hs := B.scarce hq.strata.fits t₁
  obtain ⟨R,hg,hl,hr'⟩ := hz.2 v v (beside_self _)
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from hK)
  have hm := bench_stable (P₀ := P) hg hl hr' he.upper (hk.trans hb)
  suffices hf' : 1/2 ≤ P.law.eval (share E ζ τ K (ℓ.area L l) (ℓ.small L l k v)) by
    obtain ⟨a,_,ha⟩ := hb' hζ' P.total hm hd hE hf'
    exact ⟨a,ha⟩
  apply le_of_mul_le_mul_left _ hζ
  unfold fees at hf
  linarith only [hh,hv,hs,hr,hf]

end Mott.Wind
