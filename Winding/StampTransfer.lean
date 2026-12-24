module

public import Winding.StampProjection

/-! # Joint moments and real-twist characteristic functions with all hop times retained -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem transfer (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (f : Spec.Path L → E) (hi : MeasureTheory.Integrable f (pathGibbs L U t β)) :
    MeasureTheory.Integrable (fun z => f z.1) (timedGibbs L U t β) ∧
      (∫ z, f z.1 ∂timedGibbs L U t β) = ∫ p, f p ∂pathGibbs L U t β := by
  have h := forget hl hu ht hb
  refine ⟨(h.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rw [← h.map_eq] at hi ⊢
  exact (integral_map h.measurable.aemeasurable hi.aestronglyMeasurable).symm

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

theorem transfer_record (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (f : Spec.Path L → E) (g : Sample L → E) (he : ∀ z, f (record z) = g z)
    (hi : MeasureTheory.Integrable g (gibbs L (t/U) (β*U))) :
    MeasureTheory.Integrable (fun z => f z.1) (timedGibbs L U t β) ∧
      (∫ z, f z.1 ∂timedGibbs L U t β) = ∫ z, g z ∂gibbs L (t/U) (β*U) := by
  have hm : Measurable f := fun _ _ => trivial
  have hr := (record_measurable L).aemeasurable (μ := gibbs L (t/U) (β*U))
  have hh : MeasureTheory.Integrable f (pathGibbs L U t β) := by
    rw [pathGibbs,integrable_map_measure hm.aestronglyMeasurable hr]
    simp only [Function.comp_def,he]
    exact hi
  obtain ⟨ha,h⟩ := transfer hl hu ht hb f hh
  refine ⟨ha,h.trans ?_⟩
  rw [pathGibbs,integral_map hr hm.aestronglyMeasurable]
  simp only [he]
end

open Matrix NormedSpace in
theorem timed_moments (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) (i : Axis) :
    let μ := timedGibbs L U t β
    MeasureTheory.Integrable (fun z => pathAbs i z.1) μ ∧
    (∀ a, MeasureTheory.Integrable (fun z => pathExp i a z.1) μ) ∧
    ∀ φ, MeasureTheory.Integrable (fun z => pathCharacter i φ z.1) μ ∧
      (∫ z, pathCharacter i φ z.1 ∂μ) =
        trace (exp (-β • magnetic L U t i φ)) / (Z L (t/U) (β*U) : ℂ) := by
  obtain ⟨_,_,_,he,ha,_,_,_,_,_,_,_,hf⟩ := integral_law L hl U t β hu ht hb i
  refine ⟨(transfer_record hl hu ht hb (pathAbs i) _ ?_ ha).1,fun a =>
    (transfer_record hl hu ht hb (pathExp i a) _ ?_ (he a)).1,fun φ => ?_⟩
  · intro z
    simp only [pathAbs,absolutePairs,record_turn]
    rfl
  · intro z
    simp only [pathExp,record_turn]
    rfl
  obtain ⟨hi,hc⟩ := hf φ
  have hh (z : Sample L) : pathCharacter i φ (record z) = character i φ z := by
    simp only [pathCharacter,character,record_turn]
    rfl
  obtain ⟨hr,h⟩ := transfer_record hl hu ht hb _ _ hh hi
  refine ⟨hr,h.trans (hc.trans ?_)⟩
  rw [magnetic_scale L hu]
  rfl

end Mott.Wind.Time
