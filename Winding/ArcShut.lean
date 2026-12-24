module

public import Winding.ArcRelace

/-! # Invariance of the unmarked cycles under terminal rewiring -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

open Probe
variable {α : Type} [Fintype α] {f : Perm α} {p x y : α} {P T B : Finset α}


variable {g : Perm α}

omit [Fintype α] in
theorem path_iff (hg : onPins P g) : Arc (g*f) P p x ↔ Arc f P p x := by
  refine ⟨fun h => ?_, path_relaced hg⟩
  have he := path_relaced hg.symm h
  rwa [show g.symm = g⁻¹ from rfl,inv_mul_cancel_left] at he

theorem live_iff (hg : onPins P g) : Live (g*f) P x ↔ Live f P x := by
  constructor
  · rintro hx
    obtain ⟨p,h⟩ := hx.arc
    exact ((path_iff hg).mp h).live
  intro hx
  obtain ⟨p,h⟩ := hx.arc
  exact (path_relaced hg h).live

theorem covered_relaced (hg : onPins P g) : covered (g*f) P ↔ covered f P :=
  forall_congr' fun _ => live_iff hg

theorem missed_relaced (hg : onPins P g) : missed (g*f) P = missed f P := by
  ext
  rw [mem_missed,mem_missed,live_iff hg]

theorem keep_missed (hg : onPins P g) (hm : missed f P ∈ loops f) :
    missed (g*f) P ∈ loops (g*f) := by
  rw [missed_relaced hg]
  refine same_loop hm fun x hx => ?_
  have hn := disjoint_left.mp (disjoint_missed f P) ((loop_closed hm x).mpr hx)
  exact (hg _ hn).symm

theorem missed_iff (hg : onPins P g) :
    missed (g*f) P ∈ loops (g*f) ↔ missed f P ∈ loops f := by
  refine ⟨fun h => ?_,keep_missed hg⟩
  have he := keep_missed hg.symm h
  rwa [show g.symm = g⁻¹ from rfl,inv_mul_cancel_left] at he

def shut (f : Perm α) (P : Finset α) := (nextPin f P)⁻¹ * f

theorem shut_solo (f : Perm α) (P : Finset α) : solo (shut f P) P := by
  rw [solo_iff,shut,next_relaced (g := (nextPin f P)⁻¹) (next_onPins f P).symm,inv_mul_cancel]

def pathSet (f : Perm α) (P : Finset α) (p : α) := univ.filter (Arc f P p)

theorem loop_shut (f : Perm α) (hp : p ∈ P) : loop (shut f P) p = pathSet f P p := by
  ext x
  rw [path_closed ((solo_iff _ _).mp (shut_solo f P)) hp,pathSet,mem_filter,
    and_iff_right (mem_univ x),shut,path_iff (g := (nextPin f P)⁻¹) (next_onPins _ _).symm]

end Mott.Wind.Pinned
