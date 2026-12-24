module

public import Winding.FockExcess

/-! # Left modes spend one site, right modes add at most one -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {i j : κ}

def Band (S : Finset κ) (d : ℝ) (X : State κ) := ∀ x, d < excess S x → X x = 0

variable {S : Finset κ} {d : ℝ} {X Y : State κ}

theorem Band.add (hx : Band S d X) (hy : Band S d Y) : Band S d (X + Y) :=
  fun x h => by rw [Pi.add_apply,hx x h,hy x h,add_zero]

theorem Band.smul (hx : Band S d X) (c : ℝ) : Band S d (c • X) :=
  fun x h => by rw [Pi.smul_apply,hx x h,smul_zero]

theorem Band.sub (hx : Band S d X) (hy : Band S d Y) : Band S d (X - Y) :=
  fun x h => by rw [Pi.sub_apply,hx x h,hy x h,sub_zero]

theorem Band.neg (hx : Band S d X) : Band S d (-X) :=
  fun x h => by rw [Pi.neg_apply,hx x h,neg_zero]

theorem Band.weaken (hx : Band S d X) (hi : i ∉ S) : Band (insert i S) d X :=
  fun x h => hx x (h.trans_le (excess_le hi x))

theorem Band.first (hx : Band S (d+1) X) (hi : i ∉ S) : Band (insert i S) d (left i X) := by
  intro x h
  rw [excess_next hi] at h
  rw [left_at,hx _ (by linarith),mul_zero]

theorem Band.second (hx : Band S d X) (v : κ → ℝ) : Band S (d+1) (blade v X) := by
  intro x h
  rw [blade_apply,Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [Pi.smul_apply,right_at,hx _ (by linarith [excess_step S x j]),mul_zero,smul_zero]

theorem band_vac (S : Finset κ) : Band S 0 vac := by
  intro x h
  exact flag_zero fun he => by rw [he,excess_vac] at h; exact lt_irrefl _ h

end Mott.Wind.Fock
