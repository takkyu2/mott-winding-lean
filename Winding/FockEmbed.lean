module

public import Winding.FockObserve

/-! # A test of S has at least half of its excited sites in S -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable [Fintype ι] [DecidableEq ι] {a b : Toss ι}

def Looks (S : Finset ι) (g : Toss ι → ℝ) :=
  ∀ a b, (∀ i ∈ S, a i = b i) → g a = g b

omit [Fintype ι] in
theorem same_restrict (S : Finset ι) (a : Toss ι) :
    ∀ i ∈ S, restrict S a i = a i := by
  intro i hi
  simp [restrict,hi]

def coeff (S : Finset ι) (g : Toss ι → ℝ) (a : Toss ι) :=
  if restrict S a = a then g a else 0

theorem sum_lift {S : Finset ι} {g : Toss ι → ℝ} (hg : Looks S g) (X : State κ) :
    lift F X g =
      ∑ a, coeff S g a • sieve F a S.toList X := by
  simp_rw [partial_sum,Finset.smul_sum]
  rw [lift]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  symm
  rw [sum_eq_single_of_mem (restrict S b) (mem_univ _)]
  · have he := (agree S (restrict S b) b).mpr (same_restrict S b)
    rw [coeff,ite_eq_left he,he,ite_eq_left rfl,hg _ _ (same_restrict S b)]
  intro a _ hn
  by_cases ha : restrict S a = a
  · rw [ha,ite_eq_right (Ne.symm hn),smul_zero]
  rw [coeff,ite_eq_right ha,zero_smul]

def embed (v : κ → ℝ) (g : Toss ι → ℝ) :=
  blade v (lift F (blade v vac) g)

theorem embed_band (v : κ → ℝ) {S : Finset ι} {g : Toss ι → ℝ} (hg : Looks S g) :
    Band (S.image F.site) 0 (embed F v g) := by
  intro x hx
  rw [embed,sum_lift F hg,map_sum,Finset.sum_apply]
  refine sum_eq_zero fun a _ => ?_
  have he := (controlled_sieve F v a (nodup_toList S)).2
  rw [toList_toFinset] at he
  rw [map_smul,Pi.smul_apply,he _ hx,smul_zero]

end Mott.Wind.Fock
