module

public import Winding.FockIP

/-! # Commuting observations of an orthonormal frame -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}

structure Frame (ι κ : Type) [Fintype κ] where
  site : ι ↪ κ
  mode : ι → κ → ℝ
  unit : ∀ i, dot (mode i) (mode i) = 1
  orth : ∀ ⦃i j⦄, i ≠ j → dot (mode i) (mode j) = 0

variable (F : Frame ι κ) {i j : ι}

def read (i : ι) : Operator κ := (left (F.site i)).comp (blade (F.mode i))

theorem read_at (i : ι) (X : State κ) : read F i X = left (F.site i) (blade (F.mode i) X) := rfl

theorem blade_left (i : κ) (v : κ → ℝ) (X : State κ) :
    blade v (left i X) = -left i (blade v X) := by rw [left_blade,neg_neg]

theorem read_sq (i : ι) (X : State κ) : read F i (read F i X) = X := by
  rw [read_at,read_at,blade_left,map_neg,left_left,blade_sq,F.unit]
  simp

theorem read_self (i : ι) (X Y : State κ) : ip (read F i X) Y = ip X (read F i Y) := by
  rw [read_at,read_at,ip_left,ip_blade,left_blade,ip_neg]

theorem read_left_ne (h : i ≠ j) (X : State κ) :
    read F i (left (F.site j) X) = left (F.site j) (read F i X) := by
  rw [read_at,read_at,blade_left,map_neg,left_swap (F.site.injective.ne h),neg_neg]

theorem read_left (i : ι) (X : State κ) :
    read F i (left (F.site i) X) = -blade (F.mode i) X := by
  rw [read_at,blade_left,map_neg,left_left]

theorem read_comm (i j : ι) (X : State κ) : read F i (read F j X) = read F j (read F i X) := by
  by_cases he : i = j
  · rw [he]
  rw [read_at F j X,read_left_ne F he,read_at F i X,read_left_ne F (Ne.symm he),
    read_at,read_at,blade_swap (F.orth he),map_neg,map_neg,left_swap (F.site.injective.ne (Ne.symm he)),
    neg_neg]

end Mott.Wind.Fock
