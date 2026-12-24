module

public import Winding.FockComplete

/-! # One left mode reverses exactly one observation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem read_change (a : Toss ι) (i j : ι) (X : State κ) :
    half F a i (left (F.site j) X) = left (F.site j) (half F (turn j a) i X) := by
  rw [half_at,half_at,map_smul,map_add,map_smul]
  by_cases h : i = j
  · subst j
    rw [read_left,read_at,left_left,show turn i a i = !a i by simp [turn],sign_not,smul_neg,neg_smul]
  rw [read_left_ne F h,show turn j a i = a i from Function.update_of_ne h _ _]

omit [Fintype ι] in
theorem sieve_change (a : Toss ι) (s : List ι) (j : ι) (X : State κ) :
    sieve F a s (left (F.site j) X) =
      left (F.site j) (sieve F (turn j a) s X) := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [sieve_cons,sieve_cons,ih,read_change]

theorem project_left (a : Toss ι) (j : ι) (X : State κ) :
    project F a (left (F.site j) X) =
      left (F.site j) (project F (turn j a) X) := sieve_change F a _ j X

omit [DecidableEq ι] in
theorem project_right (a : Toss ι) (j : ι) (X : State κ) :
    project F a (blade (F.mode j) X) = -sign (a j) • project F a (left (F.site j) X) := by
  have he := project_read F a j (left (F.site j) X)
  rw [read_left,map_neg] at he
  rw [neg_smul,← he,neg_neg]

omit [DecidableEq ι] in
theorem project_extra {z : κ} (hz : ∀ i, F.site i ≠ z) (a : Toss ι) (X : State κ) :
    project F a (left z X) = left z (project F a X) := by
  unfold project
  generalize (univ : Finset ι).toList = s
  induction s with
  | nil => rfl
  | cons i s ih =>
    have he (Y : State κ) : read F i (left z Y) = left z (read F i Y) := by
      rw [read_at,read_at,blade_left,map_neg,left_swap (hz i),neg_neg]
    rw [sieve_cons,sieve_cons,ih,half_at,half_at,he,map_smul,map_add,map_smul]

end Mott.Wind.Fock
