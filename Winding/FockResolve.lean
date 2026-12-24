module

public import Winding.FockSieve

/-! # Resolution of the identity on a complete set of observations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable {a b : Toss ι}

theorem sieve_match (s : List ι) (he : ∀ i ∈ s, a i = b i) :
    sieve F a s = sieve F b s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have hj := he j (by simp)
    rw [sieve,sieve,ih (fun i hi => he i (List.mem_cons_of_mem _ hi))]
    unfold half
    rw [hj]

variable [DecidableEq ι]

theorem half_both (a : Toss ι) (j : ι) (X : State κ) :
    half F a j X + half F (turn j a) j X = X := by
  rw [half_at,half_at,show turn j a j = !a j by simp [turn],sign_not]
  module

theorem no_kernel {s : List ι} (hn : s.Nodup) {X : State κ} (hz : ∀ a, sieve F a s X = 0) :
    X = 0 := by
  induction s with
  | nil => exact hz (zeroBits _)
  | cons j s ih =>
    obtain ⟨hj,hs⟩ := List.nodup_cons.mp hn
    apply ih hs
    intro a
    have ht : sieve F a s = sieve F (turn j a) s := by
      apply sieve_match
      rintro i hi
      exact (Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi)) _ _).symm
    rw [← half_both F a j (sieve F a s X),← sieve_cons,hz,zero_add,ht,← sieve_cons,hz]

omit [DecidableEq ι]
variable [Fintype ι]

def project (a : Toss ι) := sieve F a univ.toList

theorem project_read (a : Toss ι) (i : ι) (X : State κ) :
    project F a (read F i X) = sign (a i) • project F a X := by
  rw [project,← read_sieve,sieve_eigen F a _ (by simp)]

theorem eigen (a : Toss ι) (i : ι) (X : State κ) :
    read F i (project F a X) = sign (a i) • project F a X :=
  sieve_eigen F a _ (by simp) X

theorem project_id (a : Toss ι) (s : List ι) (X : State κ) :
    sieve F a s (project F a X) = project F a X := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    rw [sieve_cons,ih,half_at,eigen]
    cases h : a j <;> norm_num [sign] <;> module

end Mott.Wind.Fock
