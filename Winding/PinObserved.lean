module

public import Winding.PinVisible

/-! # Measured arc energy equals the energy of the splits that use a given gate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)
open Probe
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)
variable {i : ι} {c : Toss ι}

def exposed (i : ι) :=
  (fair ι).law.eval fun a => reported (signed D univ h) (D.run a) (pins D i)

theorem visible_energy (hb : D.Built) (hc : loop (D.run c) (D.left i) = univ) :
    exposed D h i =
      2 * twins D univ (D.left i) (separated (signed D univ h) (D.right i)) := by
  have hi := marked_isometry D h hb (pins D i)
  rw [cover_probability D hb,hidden_mean _ D hb] at hi
  have hh := separate_mean (signed D univ h) D i
  simp_rw [signed_sum D univ h] at hh
  rw [isometry D hb hc h,gates_all] at hh
  unfold exposed
  linarith only [hi,hh]

theorem visible_charge (hb : D.Built) (hc : loop (D.run c) (D.left i) = univ) :
    exposed D (rooted D q (D.left i) univ) i =
      2 * twins D univ (D.left i) (separated q (D.right i)) := by
  rw [visible_energy D _ hb hc]
  refine congrArg (2 * ·) (twins_congr D fun a ha => ?_)
  rw [separated,separated,signed_sum,off,rooted_closed D q hb hc ha.2 sdiff_subset]
  exact fun ht => (mem_sdiff.mp ht).2 (own _ _)

end Mott.Wind.Pinned
