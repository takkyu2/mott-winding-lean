module

public import Winding.FockChange

/-! # The equations produced by a closed cut -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable [Fintype ι] {a b : Toss ι} {z : ι → ℝ}

def Cut (a : Toss ι) (z : ι → ℝ) : Prop :=
  ∀ X : State κ, (∑ i, z i • right (F.site i) X) =
      ∑ i, (-sign (a i) * z i) • blade (F.mode i) X

theorem cut_project (hc : Cut F a z) (b : Toss ι) (X : State κ) :
    (∑ i, z i • project F b (right (F.site i) X)) =
      ∑ i, (sign (a i)*sign (b i)*z i) • project F b (left (F.site i) X) := by
  have he := congrArg (project F b) (hc X)
  simp only [map_sum,map_smul,project_right,smul_smul] at he
  refine he.trans (sum_congr rfl fun i _ => ?_)
  congr 1
  ring

theorem cut_center (hc : Cut F a z) (X : State κ) :
    ∑ i, z i • project F a (right (F.site i) X - left (F.site i) X) = 0 := by
  simp only [map_sub,smul_sub,sum_sub_distrib,cut_project F hc a,sign_cancel,one_mul,sub_self]

theorem vacuum_zero (hc : Cut F a z) (hj : z j ≠ 0) : project F a vac = 0 := by
  have he := cut_center F hc (left (F.site j) vac)
  rw [sum_eq_single_of_mem j (mem_univ _)] at he
  · rw [← neg_eq_iff_eq_neg.mpr (left_right (F.site j) (F.site j) vac),
      vac_flip,left_left,map_sub,map_neg] at he
    have ht := (smul_eq_zero.mp he).resolve_left hj
    ext x
    have hv := congrFun ht x
    simp only [Pi.neg_apply,Pi.sub_apply,Pi.zero_apply] at hv ⊢
    linarith only [hv]
  intro i _ hn
  rw [← neg_eq_iff_eq_neg.mpr (left_right (F.site j) (F.site i) vac),
    vac_flip,left_swap (F.site.injective.ne hn),sub_self,map_zero,smul_zero]

theorem cut_linear (hc : Cut F a z) (b : Toss ι) :
    (∑ i, (1 - sign (a i)*sign (b i)) • z i • project F b (left (F.site i) vac)) = 0 := by
  have he := cut_project F hc b vac
  simp only [vac_flip] at he
  simp only [sub_smul,one_smul,sum_sub_distrib,sub_eq_zero]
  simp only [smul_smul]
  exact he

end Mott.Wind.Fock
