module

public import Winding.FockResolve

/-! # Orthogonality of different outcomes and completeness -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable [Fintype ι] {a b : Toss ι}

theorem sign_distinct {u v : Bool} (hne : u ≠ v) : sign u ≠ sign v := by
  cases u <;> cases v <;> norm_num [sign] at *

theorem project_zero (hne : a ≠ b) (X : State κ) :
    project F a (project F b X) = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have he := project_read F a j (project F b X)
  rw [eigen,map_smul] at he
  have hh : (sign (b j) - sign (a j)) • project F a (project F b X) = 0 := by
    rw [sub_smul,he,sub_self]
  exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (sign_distinct (Ne.symm hj)))

theorem project_orth (hne : a ≠ b) (X Y : State κ) :
    ip (project F a X) (project F b Y) = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have he := read_self F j (project F a X) (project F b Y)
  rw [eigen,eigen,ip_smul,ip_swap,ip_smul,ip_swap (project F b Y)] at he
  exact (mul_eq_zero.mp (by rw [sub_mul,he,sub_self] :
    (sign (a j) - sign (b j)) * ip (project F a X) (project F b Y) = 0)).resolve_left
    (sub_ne_zero.mpr (sign_distinct hj))

theorem complete [DecidableEq ι] (X : State κ) : (∑ a, project F a X) = X := by
  classical
  rw [← sub_eq_zero]
  apply no_kernel F (nodup_toList univ)
  intro a
  change project F a _ = _
  rw [map_sub,map_sum,sum_eq_single_of_mem a (mem_univ _)]
  · exact sub_eq_zero.mpr (project_id F a univ.toList X)
  exact fun _ _ hn => project_zero F (Ne.symm hn) X

end Mott.Wind.Fock
