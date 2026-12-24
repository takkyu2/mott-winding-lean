module

public import Mott.Dial

/-! # Closing the time circle once gives the physical permutation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {p n m : ℕ}


def terminal (n m : ℕ) : Stamp n m := (Fin.last m,Fin.last n)

theorem tick_induction {A : Stamp n m → Prop} (h₀ : A (0,0))
    (hs : ∀ t, t ≠ terminal n m → A t → A (tick n m t)) (t : Stamp n m) : A t := by
  have hin (j : Fin (m+1)) (h : A (j,0)) (i : Fin (n+1)) : A (j,i) := by
    induction i using Fin.induction with
    | zero => exact h
    | succ i ih => simpa using hs (j,i.castSucc) (by simp [terminal]) ih
  obtain ⟨j,i⟩ := t
  apply hin
  induction j using Fin.induction with
  | zero => exact h₀
  | succ j ih =>
    simpa using hs (j.castSucc,Fin.last n) (by simp [terminal]) (hin _ ih _)

variable (π : Reel p n m)

def markPort (t : Stamp n m) (a : Fin p) : Port p n m := (t,offsetPerm π t a)

@[simp] theorem mark_zero (a : Fin p) : markPort π (0,0) a = sectionAt (0,0) a := by
  rw [markPort,offsetPerm_zero]; rfl

theorem mark_step (t : Stamp n m) (a : Fin p) :
    dial π (markPort π t a) =
      markPort π (tick n m t) ((if t = terminal n m then turn π else 1 : Wiring p) a) := by
  obtain ⟨j,i⟩ := t
  rw [markPort,markPort,dial_apply,← Perm.mul_apply,advance_dial]
  simp only [terminal,Prod.mk.injEq,Perm.mul_apply]

theorem mark_same (t : Stamp n m) (a : Fin p) :
    (dial π).SameCycle (sectionAt (0,0) a) (markPort π t a) := by
  refine tick_induction (A := fun t => (dial π).SameCycle (sectionAt (0,0) a) (markPort π t a))
    (by rw [mark_zero]) ?_ t
  intro s hs ih
  have h := Perm.sameCycle_apply_right.mpr ih
  rw [mark_step,ite_eq_right hs] at h
  exact h

theorem turn_step (a : Fin p) :
    (dial π).SameCycle (sectionAt (0,0) a) (sectionAt (0,0) (turn π a)) := by
  have he := Perm.sameCycle_apply_right.mpr (mark_same π (terminal n m) a)
  have ht : tick n m (terminal n m) = (0,0) := by simp [terminal]
  rwa [mark_step,ite_eq_left rfl,ht,mark_zero] at he

theorem past_step (z : Port p n m) : (turn π).SameCycle (past π z) (past π (dial π z)) := by
  obtain ⟨t,b⟩ := z
  obtain ⟨a,rfl⟩ := (offsetPerm π t).surjective b
  change (turn π).SameCycle (past π (markPort π t a)) (past π (dial π (markPort π t a)))
  rw [mark_step]
  simp only [past,markPort,symm_apply_apply]
  split
  · exact Perm.sameCycle_apply_right.mpr .rfl
  exact .rfl

theorem dial_section : SectionOf (dial π) (turn π) (sectionAt (0,0)) := by
  intro a b
  constructor
  · intro h
    have hh := follow (A := fun z => (turn π).SameCycle a (past π z))
      (by rw [past_zero]) h (fun z h => h.trans (past_step π z))
    rwa [past_zero] at hh
  intro h
  exact follow (A := fun i => (dial π).SameCycle (sectionAt (0,0) a) (sectionAt (0,0) i))
    .rfl h (fun z h => h.trans (turn_step π z))

end Mott
