module

public import Mott.StrataSparse
public import Mott.Brief

/-! # The physical inputs for a common conditional circuit -/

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

structure Realization (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (u : Occ (Site L) p) (σ : Toss ι → Wiring p) (C S : ℕ) (ε : ℝ) : Prop where
  season : F.Season ℓ (ℓ.useful A) C S ε
  fence : F.Fence (ℓ.useful A) (inner L)
  costs : Costs ℓ M C S ε
  zone : ℓ.zoned L
  home : ∀ i, F.home i = coords (place u i)
  name : ∀ x, F.name x = resident u (wrap L x)
  only : ∀ s, ℓ.useful A (parent H (coords s)) → number u s = 1
  cycle : ∀ c, SectionOf (F.machine.run c) (σ c) (sectionAt (0,0))
  period : ∀ c i, (F.machine.run c ^ ((M+1)*(N+1))) (sectionAt (0,0) i) =
      sectionAt (0,0) (σ c i)

def Layout.usable (ℓ : Layout H) (A : Point → Prop) (s : Site L) :=
  ℓ.useful A (parent H (coords s)) ∧ parent H (coords s) ∉ reservoir ℓ A

namespace Realization
variable (h : F.Realization ℓ A u σ C S ε)
include h

theorem at_home (hs : number u s = 1) : F.home (resident u s) = coords s := by
  rw [h.home,place_resident hs]

theorem at_origin (hs : number u s = 1) :
    F.Listed (sectionAt (0,0) (resident u s)) ∧
      F.box (sectionAt (0,0) (resident u s)) = parent H (coords s) := by
  have he : F.loc (sectionAt (0,0) (resident u s)) = coords s := h.at_home hs
  refine ⟨?_,by rw [box,he]⟩
  rw [Listed,he,mark,h.name,wrap_coords]
  rfl

theorem absorber {z : Port p N M} (hz : z ∈ F.smallPins ℓ A) :
    F.box z ∈ reservoir ℓ A := by
  obtain ⟨⟨j,x⟩,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨X,hX,hx⟩ := mem_biUnion.mp (mem_product.mp hx).2
  have ho : ℓ.occupied A := by
    by_contra hn; simp [reservoir,hn] at hX
  have hs := h.season.sound X (ho.seed.good _ hX)
  rw [(hs.label hx j).2.2]; exact hX

theorem avoid (ho : ℓ.occupied A) : F.Avoid ℓ (ℓ.useful A) ε (F.smallPins ℓ A) :=
  h.season.avoid h.costs ho.seed Subset.rfl cutoff

end Realization
end Atlas

set_option synthInstance.maxSize 512
open Atlas
namespace Book
variable {τ : Type} [DecidableEq τ] [Fintype τ] [NeZero L] [NeZero K] [NeZero (3*H)]
  [NeZero p] {ℓ : Layout H} {A : Point → Prop} {C j k₀ : ℕ} {ε θ : ℝ}

theorem realization (B : Book τ L K n m p d) (g : Garden H L) (α : Stamp N M ≃ τ)
    {π : Reel p n m} (ha : B.Aligned π)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hA : A = ℓ.tested g B.cal B.two B.large (hu.plan.run α) θ B.bag) :
    ∃ F : Atlas B.Mark p N M H, F.Realization ℓ A (B.chart.profile (0,0))
      (fun c => turn (B.contacts.replace c π)) C S ε := by
  obtain ⟨w,hs,hf⟩ := B.physical g α ha hu hz hc.rows hA
  refine ⟨B.landscape g α ha w,hs,hf,hc,hz,fun _ => rfl,fun _ => rfl,?_,
    fun c => B.board_section α ha.follows c ho,fun c => B.board_turn α ha.follows c ho⟩
  intro s h
  obtain ⟨v,hv⟩ := B.screens g α hu hA
  have hr := B.shown_regular g v (hz _ h.1) (hv _ h).2
  rw [wrap_coords] at hr
  have ht := B.regular_count hr
  rw [atTime,B.chart.source] at ht
  exact ht

end Book
end Mott
