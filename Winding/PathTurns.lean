module

public import Winding.Letter
public import Winding.Lift

/-! # Erasing waiting letters preserves the lifted displacement of every set of labels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {r B β U t a d s C K b q : ℝ}

theorem lift_cons (e : Event L) (w : Word L n) (i : Axis) (A : Finset (Particle L)) :
    lift (Fin.cons e w) i A =
      e.elim 0 (fun p => if p.2 ∈ A then step p.1 i else 0) + lift w i A := by
  simp only [lift,signedHops,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_add_distrib]
  cases e <;> simp [part,increment]

theorem preserved (w : Word L n) (i : Axis) (A : Finset (Particle L)) :
    ((steps w).map fun e => if e.2 ∈ A then step e.1 i else 0).sum = lift w i A := by
  induction n with
  | zero => simp [lift,signedHops]
  | succ n ih =>
    obtain ⟨⟨e,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).surjective w
    rw [Fin.consEquiv_apply,lift_cons,← ih v]
    cases e <;> simp

theorem record_turn (z : Sample L) (i : Axis) (A : Finset (Particle L)) :
    pathTurns i (record z) A = turns i z.2.2.2 A := by
  simp only [pathTurns,pathLift,record,turns,preserved]

theorem record_self (z : Sample L) (i : Axis) :
    pathSelf i (record z) = withinCycle i z := by
  simp only [pathSelf,record_turn]
  rfl

theorem record_cross (z : Sample L) (i : Axis) :
    pathCross i (record z) = betweenCycles i z := by
  simp only [pathCross,record_turn]
  rfl

theorem record_support (z : Sample L) (hz : 0 < density r B z) :
    legal (record z).2.1 (record z).2.2 ∧
      endpoint (record z).2.1 (record z).2.2 = (record z).2.1 ∘ (record z).1 ∧
      ∀ i : Axis, ∀ A ∈ cycles (record z).1, ∃ k : ℤ, pathLift i (record z) A = L*k := by
  have hw : weight r B z.2.2.1 z.2.2.2 ≠ 0 := by
    intro h
    exact hz.ne' (by simp [density,mass,raw,h])
  have hc : finish z.2.2.1 z.2.2.2 = z.2.2.1 ∘ z.2.1 := by
    by_contra h
    exact hz.ne' (by simp [density,mass,raw,h])
  refine ⟨legal_steps _ _ hw,(endpoint_steps _ _).trans hc,fun i A ha =>
    ⟨turn z.2.2.2 i A,?_⟩⟩
  exact (preserved _ _ _).trans (cycle_lift z.2 hz.ne' i A ha)

end Mott.Wind.Time
