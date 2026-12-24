module

public import Winding.FockCAR

/-! # Linearity of the right action in an arbitrary real mode -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {i j : κ}

def dot (v w : κ → ℝ) : ℝ := ∑ i, v i * w i

def blade (v : κ → ℝ) : Operator κ := ∑ j, v j • right j

theorem blade_apply (v : κ → ℝ) (X : State κ) :
    blade v X = ∑ j, v j • right j X := by
  rw [blade,LinearMap.sum_apply]
  exact sum_congr rfl fun j _ => rfl

theorem left_blade (i : κ) (v : κ → ℝ) (X : State κ) :
    left i (blade v X) = -blade v (left i X) := by
  rw [blade_apply,blade_apply,map_sum,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [map_smul,left_right,smul_neg]

theorem right_blade (i : κ) (v : κ → ℝ) (X : State κ) :
    right i (blade v X) + blade v (right i X) = (-2 * v i) • X := by
  rw [blade_apply,blade_apply,map_sum,← sum_add_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · rw [map_smul,right_right]
    module
  intro j _ hj
  rw [map_smul,right_swap hj.symm,smul_neg,neg_add_cancel]

theorem blade_pair (v w : κ → ℝ) (X : State κ) :
    blade v (blade w X) + blade w (blade v X) = (-2 * dot v w) • X := by
  rw [blade_apply v,blade_apply v,map_sum,← sum_add_distrib,dot,mul_sum,sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,← smul_add,right_blade]
  module

theorem blade_sq (v : κ → ℝ) (X : State κ) : blade v (blade v X) = (-dot v v) • X := by
  have h := blade_pair v v X
  ext a
  have he := congrFun h a
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  linarith only [he]

theorem blade_swap {v w : κ → ℝ} (he : dot v w = 0) (X : State κ) :
    blade v (blade w X) = -blade w (blade v X) := by
  rw [← add_eq_zero_iff_eq_neg,blade_pair,he,mul_zero,zero_smul]

end Mott.Wind.Fock
