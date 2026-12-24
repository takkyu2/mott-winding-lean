module

public import Mott.Realization

/-! # The stratified extraction is always a legitimate trial, including empty histories -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} [Fintype ι] [NeZero L] [NeZero p]
  {ε : ℝ} {C : ℕ} {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {s : Site L}
variable {l j : ℕ} {w : ℓ.Index l × Site (ℓ.sideAt j)}

structure Layout.Density (ℓ : Layout H) (l j : ℕ) : Prop where
  sub : j ≤ l
  fits : l ≤ ℓ.d
  count : (ℓ.b^(l-j))^3 = ℓ.capacity
  scale : (4:ℝ)^l*((ℓ.b:ℝ)^(l-j))^3 ≤ (ℓ.σ^l)^2

def Layout.picked (ℓ : Layout H) (A : Point → Prop) (u : Occ (Site L) p) (N M l j : ℕ)
    (w : ℓ.Index l × Site (ℓ.sideAt j)) : Finset (Port p N M) :=
  Samplers.draw u (ℓ.usable A) (sectionAt (0,0)) (ℓ.sample L l j w)

omit [NeZero L] in
theorem Layout.Density.card (hd : ℓ.Density l j) : Fintype.card (ℓ.Offset l j) = ℓ.capacity :=
  (site_card _).trans hd.count

namespace Realization
variable (h : F.Realization ℓ A u σ C S ε) (hd : ℓ.Density l j)
include h

theorem picked {z : Port p N M} (hz : z ∈ ℓ.picked A u N M l j w) :
    F.Listed z ∧ ℓ.useful A (F.box z) ∧ z.1.1 = 0 ∧ z ∉ F.smallPins ℓ A := by
  obtain ⟨v,hv,rfl⟩ := Samplers.mem_draw.mp hz
  obtain ⟨hl,hb⟩ := h.at_origin (h.only _ hv.1)
  rw [hb]
  exact ⟨hl,hv.1,rfl,fun he => hv.2 (hb ▸ h.absorber he)⟩

include hd

theorem position {z : Port p N M} (hz : z ∈ ℓ.picked A u N M l j w) :
    ∃ v : ℓ.Offset l j, parent (ℓ.b^j) (F.box z) = ℓ.sub l j w.1 v ∧
      sectionAt (0,0) (resident u (ℓ.sample L l j w v)) = z := by
  obtain ⟨v,hv,rfl⟩ := Samplers.mem_draw.mp hz
  refine ⟨v,?_,rfl⟩
  rw [(h.at_origin (h.only _ hv.1)).2,Layout.sample,← parent_mul,
    h.zone.site_coords hd.fits hd.sub]
  exact parent_child _ _

theorem sample_inj (w : ℓ.Index l × Site (ℓ.sideAt j)) :
    Set.InjOn (parent (ℓ.b^j) ∘ F.box) (ℓ.picked A u N M l j w) := by
  intro z hz v hv he
  obtain ⟨s,hs,rfl⟩ := h.position hd hz
  obtain ⟨t,ht,rfl⟩ := h.position hd hv
  simp only [Function.comp_apply,hs,ht] at he
  rw [child_inj _ _ he]

theorem trial (w : ℓ.Index l × Site (ℓ.sideAt j)) :
    F.Trial ℓ (ℓ.useful A) (ℓ.picked A u N M l j w) := by
  have hh : (ℓ.picked A u N M l j w).card ≤ (ℓ.b^(l-j))^3 :=
    (Samplers.draw_size u _ _ _).trans_eq (site_card _)
  have hk : 1 ≤ ℓ.K := ℓ.positive
  refine ⟨fun _ hz => (h.picked hz).1,fun _ hz => (h.picked hz).2.1,?_,?_,?_⟩
  · exact fun _ hz _ hv _ => (h.picked hv).2.2.1.trans (h.picked hz).2.2.1.symm
  · rw [hd.count] at hh; exact hh.trans (Nat.le_mul_of_pos_left _ hk)
  exact sparse_strata ℓ.scale ℓ.growth (h.sample_inj hd w) hh hd.scale (by exact_mod_cast hk)

theorem sample_return (w : ℓ.Index l × Site (ℓ.sideAt j)) :
    let T := ℓ.picked A u N M l j w
    (fair ι).law.eval (fun c => (returns (F.machine.run c) (T ∪ F.smallPins ℓ A) T : ℝ)) ≤
      Fintype.card (ℓ.Offset l j)*ε^4 := by
  let T := ℓ.picked A u N M l j w
  have hk : T.card ≤ Fintype.card (ℓ.Offset l j) := Samplers.draw_size _ _ _ _
  by_cases ht : T.Nonempty
  · obtain ⟨z,hz⟩ := ht
    have ho : ℓ.occupied A := ⟨_,(h.picked hz).2.1⟩
    have he : Disjoint T (F.smallPins ℓ A) := disjoint_left.mpr fun _ hv => (h.picked hv).2.2.2
    exact (h.season.count_return h.costs ho.seed Subset.rfl cutoff (h.trial hd w) he).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
  have he : ℓ.picked A u N M l j w = ∅ := not_nonempty_iff_eq_empty.mp ht
  simp only [he,returns,filter_empty,card_empty,Nat.cast_zero,Weighted.eval_const,zero_mul]
  positivity

theorem coarse {D : ℝ} (hD : 0 ≤ D) (hp : (p:ℝ) ≤ D * (ℓ.sideAt ℓ.d:ℝ)^3) (t : ℕ) :
    (fair ι).law.eval (fun c => meetings (ℓ.area L l) t (u,σ c)) ≤
      ε^4 + D*((↑((M+1)*H^3:ℕ)):ℝ)*(fair ι).law.eval (fun c => largest (σ c)) +
      2*discarded (ℓ.area L l) (ℓ.usable A) := by
  apply (h.zone.strata hd.fits hd.sub).conditional (T := F.smallPins ℓ A)
    (fun z hz => h.only z hz.1) hD _ _ (fair ι).law (fair ι).total σ F.machine.run
    h.cycle (h.sample_return hd) t
  · rw [mul_assoc,← Nat.cast_mul,ℓ.mass_card hd.fits hd.sub,Nat.cast_pow]
    exact hp
  rw [← Nat.cast_mul,hd.card]
  exact Nat.cast_le.mpr (F.small_size ℓ A)

end Realization
end Atlas
end Mott
