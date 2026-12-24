module

public import Winding.FockDifference

/-! # Embedding a weighted function into an orthogonal sum of outcomes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable [Fintype ι] {a b : Toss ι} {z : ι → ℝ}

def norm (v : κ → ℝ) := dot v v

def weight (a : Toss ι) (X : State κ) := ip (project F a X) (project F a X)

variable [DecidableEq ι]

def lift (X : State κ) (g : Toss ι → ℝ) : State κ := ∑ a, g a • project F a X

theorem project_weight (a : Toss ι) (X : State κ) (g : Toss ι → ℝ) :
    ip (project F a X) (lift F X g) = g a * weight F a X := by
  rw [lift,ip_sum,sum_eq_single_of_mem a (mem_univ _),ip_smul,weight]
  exact fun _ _ h => by rw [ip_smul,project_orth F (Ne.symm h),mul_zero]

theorem lift_ip (X : State κ) (f g : Toss ι → ℝ) :
    ip (lift F X f) (lift F X g) =
      ∑ a, weight F a X * f a * g a := by
  rw [ip_swap,show lift F X f = ∑ a, f a • project F a X from rfl,ip_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [ip_smul,ip_swap,project_weight]
  ring

theorem project_single (a : Toss ι) (X : State κ) :
    ip X (project F a X) = weight F a X := by
  have he := complete F X
  calc
    _ = ip (∑ b, project F b X) (project F a X) := by rw [he]
    _ = _ := by
      rw [ip_swap,ip_sum,sum_eq_single_of_mem a (mem_univ _),weight]
      exact fun b _ h => project_orth F (Ne.symm h) X X

theorem weights (X : State κ) : ∑ a, weight F a X = ip X X := by
  simp_rw [← project_single]
  rw [← ip_sum,complete]

omit [DecidableEq ι] in
theorem weight_nonneg (a : Toss ι) (X : State κ) : 0 ≤ weight F a X :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem blade_ip (v : κ → ℝ) (X Y : State κ) :
    ip (blade v X) (blade v Y) = norm v * ip X Y := by
  rw [ip_blade,blade_sq,ip_smul,neg_mul,neg_neg,norm]

end Mott.Wind.Fock
