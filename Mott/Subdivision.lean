module

public import Mott.CellAtlas

/-! # Two subdivisions of the same large boxes in the physical torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid
namespace Atlas.Layout

variable {H l j : ℕ} {ℓ : Layout H} [NeZero L] {x y : Point}

def region (ℓ : Layout H) (L l : ℕ) [NeZero L] (i : ℓ.Index l) :=
  (tiles (ℓ.sideAt l) (ℓ.root l i)).image (wrap L)

theorem zoned.regions (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (i j : ℓ.Index l) (hn : i ≠ j) :
    Disjoint (ℓ.region L l i) (ℓ.region L l j) := by
  refine disjoint_left.mpr fun s hs ht => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨y,hy,he⟩ := mem_image.mp ht
  have h := hz.inj (root_plot hl j hy) (root_plot hl i hx) he
  subst y
  exact hn (child_inj _ _ (((mem_tiles (ℓ.side_pos _)).mp hx).symm.trans
    ((mem_tiles (ℓ.side_pos _)).mp hy)))

theorem site_mem (L : ℕ) [NeZero L] (hk : k ≤ l) (i : ℓ.Index l) (u : ℓ.Offset l k)
    (w : Site (ℓ.sideAt k)) : ℓ.site L l k i u w ∈ ℓ.region L l i :=
  mem_image_of_mem _ (sub_mem hk i u w)

theorem zoned.site_coords (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (i : ℓ.Index l) (u : ℓ.Offset l k) (w : Site (ℓ.sideAt k)) :
    coords (ℓ.site L l k i u w) = child (ℓ.sideAt k) (ℓ.sub l k i u) w :=
  hz.unwrap (root_plot hl i (sub_mem hk i u w))

theorem zoned.site_inj (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (hk : k ≤ l)
    {i i' : ℓ.Index l} {u u' : ℓ.Offset l k} {w w' : Site (ℓ.sideAt k)}
    (he : ℓ.site L l k i u w = ℓ.site L l k i' u' w') :
    i = i' ∧ u = u' ∧ w = w' := by
  have ha := congrArg coords he
  rw [hz.site_coords hl hk,hz.site_coords hl hk] at ha
  obtain ⟨hb,hw⟩ := child_eq ha
  obtain ⟨hc,hu⟩ := child_eq hb
  exact ⟨child_inj _ _ hc,hu,hw⟩

theorem zoned.linked (hz : ℓ.zoned L) (hL : 3 ≤ L) (hl : l ≤ ℓ.d) (hk : k ≤ l) (r : ℝ) :
    LinkedBoxes (Site (ℓ.sideAt k)) (cubicRates L r) r (6*ℓ.sideAt k) ((ℓ.sideAt l)^3)
      (ℓ.small L l k) := by
  refine ⟨fun _ _ => boxLaw_total _ _ _,?_⟩
  intro u v huv
  let R : Bench (ℓ.Index l) (Site (ℓ.sideAt k)) (Site L) :=
    ⟨ℓ.region L l,fun i => ℓ.site L l k i u,fun i => ℓ.site L l k i v,
      fun i w => site_mem L hk i u w,fun i w => site_mem L hk i v w,hz.regions hl⟩
  refine ⟨R,⟨fun i => ?_,fun s t i => ?_⟩,rfl,rfl⟩
  · exact card_image_le.trans_eq (tiles_card _ _)
  exact ⟨in_cube hL (sub_mem hk i u s) (sub_mem hk i v t)
    (subbox_length _ huv s t) r,in_cube hL (sub_mem hk i v t) (sub_mem hk i u s)
    (subbox_length _ huv.symm t s) r⟩

def sample (ℓ : Layout H) (L l k : ℕ) [NeZero L]
    (w : ℓ.Index l × Site (ℓ.sideAt k)) (u : ℓ.Offset l k) :=
  ℓ.site L l k w.1 u w.2

theorem zoned.strata (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (hk : k ≤ l) :
    Strata (ℓ.area L l) (ℓ.sample L l k) where
  inj := by
    rintro ⟨i,w⟩ u ⟨i',w'⟩ u' he
    obtain ⟨hi,hu,hw⟩ := hz.site_inj hl hk he
    exact ⟨Prod.ext hi hw,hu⟩
  cover i f := by
    rw [area_mosaic L hk ℓ i f,Weighted.eval_swap]
    simp only [small,boxLaw,Weighted.push_eval,site,sample]

theorem mass_card (ℓ : Layout H) (hl : l ≤ ℓ.d) (hk : k ≤ l) :
    Fintype.card (ℓ.Offset l k) * Fintype.card (ℓ.Index l × Site (ℓ.sideAt k)) =
      (ℓ.sideAt ℓ.d)^3 := by
  simp only [Offset,Index,Fintype.card_prod,site_card,← mul_pow]
  have he : ℓ.b^(l-k) * (ℓ.b^(ℓ.d-l)*ℓ.sideAt k) = ℓ.sideAt ℓ.d := by
    rw [sideAt,sideAt]
    rw [show ℓ.b^(l-k) * (ℓ.b^(ℓ.d-l)*(H*ℓ.b^k)) =
        H*(ℓ.b^k*ℓ.b^(l-k)*ℓ.b^(ℓ.d-l)) by ring,
      ← pow_add,Nat.add_sub_of_le hk,← pow_add,Nat.add_sub_of_le hl]
  rw [he]

end Atlas.Layout
end Mott
