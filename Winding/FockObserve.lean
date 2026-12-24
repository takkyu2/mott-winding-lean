module

public import Winding.FockControl

/-! # Observing a subset by summing all outcomes with those values -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable [Fintype ι] {a b : Toss ι}

theorem half_select (a b : Toss ι) (i : ι) (X : State κ) :
    half F a i (project F b X) = if a i = b i then project F b X else 0 := by
  rw [half_at,eigen]
  cases a i <;> cases b i <;> norm_num [sign] <;> module

theorem sieve_select (a b : Toss ι) (s : List ι) (X : State κ) :
    sieve F a s (project F b X) =
      if ∀ i ∈ s, a i = b i then project F b X else 0 := by
  induction s with
  | nil => simp [sieve]
  | cons j s ih =>
    rw [sieve_cons,ih]
    by_cases he : ∀ i ∈ s, a i = b i
    · rw [ite_eq_left he,half_select]
      simp only [List.forall_mem_cons,and_iff_left he]
    rw [ite_eq_right he,map_zero,ite_eq_right (fun h => he fun i hi => h _ (List.mem_cons_of_mem j hi))]

variable [DecidableEq ι]

def restrict (S : Finset ι) (a : Toss ι) : Toss ι := fun i => if i ∈ S then a i else false

omit [Fintype ι] in
theorem agree (S : Finset ι) (a b : Toss ι) :
    restrict S a = restrict S b ↔ ∀ i ∈ S, a i = b i := by
  refine ⟨fun h i hi => ?_,fun h => funext fun i => ?_⟩
  · simpa [restrict,hi] using congrFun h i
  by_cases hi : i ∈ S
  · simp [restrict,hi,h i hi]
  simp [restrict,hi]

theorem partial_sum (a : Toss ι) (S : Finset ι) (X : State κ) :
    sieve F a S.toList X =
      ∑ b, if restrict S b = restrict S a then project F b X else 0 := by
  calc
    _ = sieve F a S.toList (∑ b, project F b X) := congrArg (sieve F a S.toList) (complete F X).symm
    _ = _ := by
      rw [map_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [sieve_select]
      by_cases he : restrict S b = restrict S a
      · rw [ite_eq_left he,ite_eq_left (fun i hi => (agree S a b).mp he.symm i (mem_toList.mp hi))]
      rw [ite_eq_right he,ite_eq_right (fun hn => he ((agree S a b).mpr
        (fun i hi => hn i (mem_toList.mpr hi))).symm)]

end Mott.Wind.Fock
