module

public import Winding.FockFlip

/-! # Anticommutation relations on the finite real exterior space -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {i j : κ}

theorem left_swap (hij : i ≠ j) (X : State κ) :
    left i (left j X) = -left j (left i X) := by
  ext a
  rw [left_at,left_at,Pi.neg_apply,left_at,left_at,phase_turn,phase_turn,turn_comm i j]
  rcases lt_or_gt_of_ne hij with h|h <;> simp only [h,not_lt_of_ge h.le,ite_true,ite_false] <;> ring

theorem right_swap (hij : i ≠ j) (X : State κ) :
    right i (right j X) = -right j (right i X) := by
  ext a
  rw [right_at,right_at,Pi.neg_apply,right_at,right_at,phase_turn,phase_turn,turn_comm i j]
  rw [show turn i a j = a j from Function.update_of_ne (Ne.symm hij) _ _,
      show turn j a i = a i from Function.update_of_ne hij _ _]
  rcases lt_or_gt_of_ne hij with h|h <;> simp only [h,not_lt_of_ge h.le,ite_true,ite_false] <;> ring

theorem left_right (i j : κ) (X : State κ) :
    left i (right j X) = -right j (left i X) := by
  ext a
  rw [left_at,right_at,Pi.neg_apply,right_at,left_at,phase_turn,phase_turn,turn_comm i j]
  by_cases hij : i = j
  · subst j
    rw [show turn i a i = !a i by simp [turn],sign_not]
    ring
  rw [show turn i a j = a j from Function.update_of_ne (Ne.symm hij) _ _]
  rcases lt_or_gt_of_ne hij with h|h <;> simp only [h,not_lt_of_ge h.le,ite_true,ite_false] <;> ring

def zeroBits (κ : Type) : Toss κ := fun _ => false

def vac : State κ := fun a => flag (a = zeroBits κ)

theorem vac_flip (i : κ) : right i vac = left i vac := by
  ext a
  rw [right_at,left_at]
  by_cases he : turn i a = zeroBits κ
  · have hi : a i = true := by simpa [turn,zeroBits] using congrFun he i
    simp [hi,sign]
  simp [vac,flag_zero he]

end Mott.Wind.Fock
