module

public import Winding.TimeMeasurable
public import Winding.LegalPaths

/-! # Strict ordering, legal closures and conserved integer windings on the timed space -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

theorem strict_times {x : Named L} {v : List (Hop L)} {u : Fin v.length → ℝ}
    (h : clocks U t β x v u ≠ 0) :
    StrictAnti u ∧ (∀ j, u j ∈ Set.Ioo 0 β) ∧ legal x v := by
  induction v generalizing β x with
  | nil => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,trivial⟩
  | cons e v ih =>
    simp only [clocks] at h
    split at h
    next he =>
      obtain ⟨hs,h₀,hβ⟩ := he
      obtain ⟨ha,hb,hc⟩ := ih (β := u 0) (x := updateLabel x e)
        (u := fun j => u j.succ) (right_ne_zero_of_mul h)
      refine ⟨?_,?_,hs,hc⟩
      · intro i j hij
        cases j using Fin.cases with
        | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
        | succ j =>
          cases i using Fin.cases with
          | zero => exact (hb j).2
          | succ i => exact ha (Fin.succ_lt_succ_iff.mp hij)
      intro j
      cases j using Fin.cases with
      | zero => exact ⟨h₀,hβ⟩
      | succ j => exact ⟨(hb j).1,(hb j).2.trans hβ⟩
    exact absurd rfl h

theorem record_displacement (z : Sample L) (i : Axis) :
    ((record z).2.2.map fun e => step e.1 i).sum = displacement z.2.2.2 i := by
  rw [← lift_sum z.2.1]
  unfold lift
  rw [sum_cycles]
  simpa only [record,lift,mem_univ,↓reduceIte] using preserved z.2.2.2 i univ

theorem record_total (hl : 0 < L) (z : Sample L) (hz : 0 < density 1 1 z) (i : Axis) :
    totalTurns i (record z) = (winding z.2.2.2 i : ℝ) := by
  unfold totalTurns
  simp only [record_turn]
  rw [← turn_sum z.2.1,Int.cast_sum]
  exact sum_congr rfl (fun A ha => quotient_turns hl i z hz.ne' A ha)

theorem stamp_support (hl : 0 < L) (z : Timed L) (hz : 0 < stampDensity U t β z) :
    admissible β z := by
  simp only [stampDensity] at hz
  split at hz
  next hc =>
    obtain ⟨hs,hi,hv⟩ := strict_times (right_ne_zero_of_mul hz.ne')
    refine ⟨hs,hi,hv,hc,fun i => ?_⟩
    obtain ⟨a,ha,he⟩ := closed_sample (r := 1) (B := 1) zero_lt_one zero_lt_one hv hc
    have he' : record a = z.1 := he
    rw [← he']
    exact ⟨(record_support a ha).2.2 i,winding a.2.2.2 i,
      (record_displacement a i).trans (winding_eq a.2 ha.ne' i),record_total hl a ha i⟩
  exact absurd hz (lt_irrefl _)

theorem timed_support (hl : 0 < L) (U t β : ℝ) :
    ∀ᵐ z ∂timedGibbs L U t β, admissible β z := by
  apply (ae_withDensity_iff (stamp_measurable L U t β).ennreal_ofReal).mpr
  exact ae_of_all _ fun z h => stamp_support hl z (ENNReal.ofReal_pos.mp (pos_of_ne_zero h))

end Mott.Wind.Time
