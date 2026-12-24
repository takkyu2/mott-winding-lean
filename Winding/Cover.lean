module

public import Winding.Local

/-! # Uniform selection on the physical mesh at explicit spatial scales -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512

variable {H L p N M C S j l k m i : ℕ} [NeZero L] [NeZero p]
  {ε D c r Z ξ η α ρ δ : ℝ} {ℓ : Layout H} {Y : Weighted (Tip (Site L) p)}

variable {J t₁ t₂ : ℕ} {dt h dx : ℝ} {P : MeshLaw p J (cubicRates L r) h dt}

theorem all_corrected (B : Panel ℓ N M C S ε D P.law) (hL : 3 ≤ L)
    (hq : Quality ℓ l j k i m ε D Z ξ δ ρ)
    (he : TwoCuts P (ℓ.Index l) (6*ℓ.sideAt k) (ℓ.sideAt l ^ 3)
      t₁ t₂ r Z ξ dx η)
    {E : Finset (Fin p)} (hb : (E.card:ℝ) ≤ (p:ℝ)/t₁)
    (hv : ℓ.factor l k * ((E.card:ℝ)*t₁ / ℓ.space) ≤ ξ) :
    accurate (P.draw (ℓ.Index l)) E t₁ t₂ Z η (ℓ.small L l k) := by
  have ht (u : ℓ.Offset l k) : (P.draw (ℓ.Index l)).eval
      (fun z => (ℓ.small L l k u z.2).eval (tollSmall E z.1 t₁)) ≤ ξ := by
    rw [MeshLaw.draw,Weighted.paired_eval]
    exact P.law.eval_upper P.total fun q _ =>
      (tiny_band B.zone hq.strata.fits hq.small u t₁ q E).trans hv
  intro u v h
  obtain ⟨R,hg,hl,hr⟩ := (B.zone.linked hL hq.strata.fits hq.small r).2 u v h
  rw [← hl,← hr]
  refine corrected P hg he.scaled (zero_lt_one.trans_le he.scale) hb
    (ξ := ξ) ?_ (hl.symm ▸ ht u) (hr.symm ▸ ht v)
  linarith only [he.fits,mul_nonneg (sq_nonneg Z) he.positive]

def shortCost (ℓ : Layout H) (Nmarks M : ℕ) (c u D ε : ℝ) :=
  2 * (1/(ℓ.capacity:ℝ) + ε^4 +
    c * (2*u*absorberFactor H M + (1-u)^Nmarks) + omitFraction ℓ D ε)

theorem cover_panel (B : Panel ℓ N M C S ε D P.law) (hL : 3 ≤ L)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*ℓ.space)
    (hq : Quality ℓ l j k i m ε D Z ξ δ ρ)
    (he : TwoCuts P (ℓ.Index l) (6*ℓ.sideAt k) (ℓ.sideAt l ^ 3)
      t₁ t₂ r Z ξ dx η)
    (ha : 0 ≤ α) (hη : 12*Z^2*η ≤ α^2)
    (ht : Tight ℓ P.law l k t₁ ξ) (ht' : Tight ℓ P.law l k t₂ ξ)
    (hr : rush ℓ N M t₁ / ℓ.space ≤ ρ)
    {u : ℝ} (hu : u ≤ 1) (hu' : u*p ≥ 2) {n : ℕ} (hb : (n:ℝ) ≤ (p:ℝ)/t₁)
    (hv : ℓ.factor l k * ((n:ℝ)*t₁ / ℓ.space) ≤ ξ) :
    ∃ E : Finset (Fin p), E.card ≤ n ∧
      1 - 2*η - 16*(ℓ.b^(l-k):ℕ)*(3*α) - 6*(ℓ.risk 0 D (ε^15) + ε + ρ) -
        2*shortCost ℓ n M c u D ε ≤ P.law.eval (covered E (ℓ.area L l)) := by
  obtain ⟨E,hE,hc'⟩ := arc_family B P.total hq.strata hc hp hu hu' n
  have he' : (E.card:ℝ) ≤ n := Nat.cast_le.mpr hE
  have hh := all_corrected B hL hq he (E := E) (he'.trans hb)
    ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))
        ℓ.space_pos.le) (ℓ.factor_nonneg _ _)).trans hv)
  have hz := linked_tests P (B.zone.linked hL hq.strata.fits hq.small r)
    (B.checks hq (zero_lt_one.trans_le he.scale) ht ht' hr) he
  have hm := coverage hz hh he.mono he.scale (P.draw_total _) hq.adjacent ha hη
    (Layout.area_mosaic L hq.small ℓ) (fun _ => boxLaw_total _ _ _)
  have hs := B.scarce hq.strata.fits t₁
  refine ⟨E,hE,?_⟩
  unfold shortCost
  linarith only [hm,hs,hc',hr]

end Mott.Wind
