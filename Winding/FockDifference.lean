module

public import Winding.FockCut

/-! # One and two differences between signs in the cut equations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable [Fintype ι] {a b : Toss ι} {z : ι → ℝ}

variable [DecidableEq ι]

theorem one_change (hc : Cut F (turn j a) z) (hz : z j ≠ 0) :
    project F a (left (F.site j) vac) = 0 := by
  rw [project_left,vacuum_zero F hc hz,map_zero]

theorem diff_sign {x y : Bool} (h : x ≠ y) : 1 - sign x * sign y = 2 := by
  cases x <;> cases y <;> norm_num [sign] at *

omit [DecidableEq ι] in
theorem two_change (hc : Cut F b z) (hi : b i ≠ a i) (hj : b j ≠ a j) (hne : i ≠ j)
    (he : ∀ l, l ≠ i → l ≠ j → b l = a l) :
    z i • project F a (left (F.site i) vac) + z j • project F a (left (F.site j) vac) = 0 := by
  have ht := cut_linear F hc a
  rw [← sum_subset (s₁ := ({i,j} : Finset ι)) (subset_univ _) (by
    intro k _ hk
    have h : k ≠ i ∧ k ≠ j := by simpa using hk
    rw [he k h.1 h.2,sign_cancel,sub_self,zero_smul]),sum_pair hne,diff_sign hi,diff_sign hj,
    ← smul_add] at ht
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

end Mott.Wind.Fock
