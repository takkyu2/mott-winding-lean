module

public import Winding.BackAccess

/-! # A contraction eliminating the two source jumps -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Dipole
set_option synthInstance.maxSize 512

open Probe Level Detect Mobile
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (P : Switches ι α) {x y z p : α} {U T : Finset α} {a c : Toss ι}
  {C v w d : ℝ}

/-- Collapsing [d,d+1] removes one exceptional voltage jump. -/
def close (d t : ℝ) := if t ≤ d then t else if t ≤ d+1 then d else t-1

theorem close_range (d t : ℝ) : t-1 ≤ close d t ∧ close d t ≤ t := by
  unfold close
  split_ifs <;> constructor <;> linarith

theorem close_gap (d u v : ℝ) : |close d u - close d v| ≤ |u-v| := by
  unfold close
  rw [abs_le]
  have hx := le_abs_self (u-v)
  have hy := neg_le_abs (u-v)
  split_ifs <;> constructor <;> linarith

theorem close_mono (d : ℝ) {u v : ℝ} (h : u ≤ v) : close d u ≤ close d v :=
  by unfold close; split_ifs <;> linarith

theorem close_on (h : d ≤ v) (h' : v ≤ d+1) : close d v = d := by
  unfold close
  split_ifs <;> linarith

def pinch (a b t : ℝ) := close (close a b) (close a t)

theorem pinch_gap (a b u v : ℝ) : |pinch a b u - pinch a b v| ≤ |u-v| :=
  (close_gap _ _ _).trans (close_gap _ _ _)

theorem pinch_range (a b t : ℝ) : t-2 ≤ pinch a b t ∧ pinch a b t ≤ t := by
  unfold pinch
  constructor <;> linarith only [close_range (close a b) (close a t),close_range a t]

theorem pinch_left (a b : ℝ) : pinch a b (a+1) = pinch a b a := by
  rw [pinch,pinch,close_on (by linarith : a ≤ a+1) le_rfl,close_on le_rfl (by linarith : a ≤ a+1)]

theorem pinch_right (a b : ℝ) : pinch a b (b+1) = pinch a b b := by
  have h : close a (b+1) ≤ close a b+1 := by
    have hh := close_gap a (b+1) b
    rw [add_sub_cancel_left,abs_one] at hh
    linarith only [le_abs_self (close a (b+1)-close a b),hh]
  exact (close_on (close_mono a (by linarith : b ≤ b+1)) h).trans
    (close_on le_rfl (by linarith : close a b ≤ close a b+1)).symm

end Mott.Wind.Dipole
