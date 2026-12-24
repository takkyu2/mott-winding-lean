module

public import Mott.Population

/-! # A single representative per base box suffices for the density test -/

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
variable {l t j : ℕ}

def Layout.selected (ℓ : Layout H) (X : Point) :=
  child H X (fun _ => ⟨0,ℓ.width⟩)

def beacon (F : Atlas ι p N M H) (ℓ : Layout H) (X : Point) := F.mark 0 (ℓ.selected X)

def responds (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (c : Toss ι) (X : Point) :=
  ℓ.useful A X → Live (F.machine.run c) (F.smallPins ℓ A) (F.beacon ℓ X)

namespace Realization
variable (h : F.Realization ℓ A u σ C S ε) {V : Finset Point}
include h

theorem representative (hx : ℓ.useful A X) :
    F.Listed (F.beacon ℓ X) ∧ F.box (F.beacon ℓ X) = X :=
  ((h.season.sound X hx).label (child_tiles _ _) 0).2

theorem collect (hv : Spread ℓ.b ℓ.n 1 V) (ha : ∀ X ∈ V, ℓ.useful A X) :
    F.Trial ℓ (ℓ.useful A) (V.image (F.beacon ℓ)) ∧
      (V.image (F.beacon ℓ)).card = V.card := by
  have he (X) (hx : X ∈ V) := (h.representative (ha X hx)).2
  refine ⟨regroup hv h.costs.spatial ?_ ?_ ?_ ha ?_,card_image_of_injOn ?_⟩
  · rintro z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    rwa [he X hx]
  · intro X _
    apply le_trans _ ℓ.positive
    refine card_le_one.mpr fun z hz v hv => ?_
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hv
    rw [he Y hy] at hz'
    rw [he Z hz] at hv'
    rw [hz',hv']
  · intro z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    exact (h.representative (ha X hx)).1
  · intro z hz v hv _
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hv
    rfl
  intro X hx Y hy hxy
  exact (he X hx).symm.trans ((congrArg F.box hxy).trans (he Y hy))

theorem fail (hv : Spread ℓ.b ℓ.n 1 V) :
    (fair ι).law.event (misses (F.responds ℓ A) V) ≤ ε^V.card := by
  by_cases ha : ∀ X ∈ V, ℓ.useful A X
  swap
  · rw [event_none (fun c hh => ha fun X hx =>
      by_contra fun hn => hh X hx fun hu => (hn hu).elim)]
    exact pow_nonneg h.costs.positive.le _
  by_cases hv' : V.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hv',card_empty,pow_zero]
    exact ((fair ι).law.event_le _).trans_eq (fair ι).total
  obtain ⟨X,hx⟩ := hv'
  obtain ⟨ht,he⟩ := h.collect hv ha
  have hp := (h.avoid ⟨X,ha X hx⟩).event h.costs.positive.le ht
  rw [he] at hp
  refine ((fair ι).law.event_mono ?_).trans hp
  intro c _ hh z hz
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
  exact fun hu => hh Y hy fun _ => hu

theorem signal : Rare ℓ.b ℓ.n 1 (fair ι).law (F.responds ℓ A) 1 ((ℓ.b:ℝ)^6*ε) := by
  refine ⟨ℓ.base_pos,zero_le_one,mul_nonneg (by positivity) h.costs.positive.le,?_⟩
  intro V hv
  rw [one_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (h.fail hv) (by positivity)

theorem read (hx : ℓ.useful A X) (hr : F.responds ℓ A c X) (t : ℕ) :
    1 ≤ Tip.member (u,σ c) t (wrap L (ℓ.selected X)) +
      F.toll ℓ A u t c (wrap L (ℓ.selected X)) := by
  have hp : parent H (coords (wrap L (ℓ.selected X))) = X := by
    have hh : ℓ.selected X ∈ ℓ.plot := Layout.plot_bottom.mpr (by
      rw [Layout.selected,parent_child]; exact hx.1)
    rw [h.zone.unwrap hh,Layout.selected,parent_child]
  refine h.reaches (h.only _ (hp.symm ▸ hx)) ?_ t
  specialize hr hx
  rw [beacon,mark,h.name] at hr
  exact hr

end Realization
end Atlas
end Mott
