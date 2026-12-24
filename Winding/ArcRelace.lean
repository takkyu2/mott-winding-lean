module

public import Winding.ArcChannels

/-! # Closing each arc at its initial pin -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

open Probe
variable {α : Type} [Fintype α] {f : Perm α} {p x y : α} {P T B : Finset α}


def onPins (P : Finset α) (g : Perm α) := ∀ x ∉ P, g x = x

omit [Fintype α] in
theorem onPins.symm {g : Perm α} (hg : onPins P g) : onPins P g.symm := by
  intro x hx
  exact g.symm_apply_eq.mpr (hg x hx).symm

omit [Fintype α] in
theorem onPins.maps {g : Perm α} (hg : onPins P g) (hx : x ∈ P) : g x ∈ P := by
  by_contra hn
  have he : g x = x := g.injective (hg (g x) hn)
  exact hn (he.symm ▸ hx)

theorem next_onPins (f : Perm α) (P : Finset α) : onPins P (nextPin f P) := by
  intro x hx
  change nextAt f P x = x
  rw [nextAt,dite_eq_right hx]

omit [Fintype α] in
theorem path_relaced {g : Perm α} (hg : onPins P g) (hx : Arc f P p x) :
    Arc (g*f) P p x := by
  induction hx with
  | start hp => exact .start hp
  | @pass x _ hx ih =>
    have he : (g*f) x = f x := hg _ hx
    exact he ▸ ih.pass (by rwa [he])

theorem next_relaced {g : Perm α} (hg : onPins P g) :
    nextPin (g*f) P = g * nextPin f P := by
  ext x
  by_cases hx : x ∈ P
  · have ha := next_arrival f hx
    have he : (g*f).symm (g (nextPin f P x)) = f.symm (nextPin f P x) := by
      apply (g*f).symm_apply_eq.mpr
      rw [Perm.mul_apply,apply_symm_apply]
    refine (next_arrival _ hx).unique ⟨hg.maps ha.1,?_⟩
    rw [Perm.mul_apply g (nextPin f P),he]
    exact path_relaced hg ha.2
  rw [next_onPins _ _ x hx,Perm.mul_apply,next_onPins f _ x hx,hg _ hx]

theorem path_closed (hf : nextPin f P = 1) (hp : p ∈ P) :
    x ∈ loop f p ↔ Arc f P p x := by
  refine ⟨fun h => follow (A := Arc f P p) (.start hp) (mem_loop.mp h) ?_,fun h => mem_loop.mpr h.same⟩
  intro z hz
  by_cases hn : f z ∈ P
  · have hi : Arrival f P p (f z) := ⟨hn,by rwa [symm_apply_apply]⟩
    have he := hi.unique (next_arrival f hp)
    rw [hf,Perm.one_apply] at he
    rw [he]
    exact .start hp
  exact hz.pass hn

theorem solo_iff (f : Perm α) (P : Finset α) : solo f P ↔ nextPin f P = 1 := by
  constructor
  · intro hs
    ext p
    by_cases hp : p ∈ P
    · exact (hs p hp _ (next_mem _ hp) (mem_loop.mpr (next_same f P p))).symm
    exact next_onPins _ _ _ hp
  intro hf p hp x hx hg
  exact ((path_closed hf hp).mp hg).stop hx

end Mott.Wind.Pinned
