module

public import Winding.GiantIntegrals

/-! # Taking the exact cancellation event inside a second restriction -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

variable {μ : Measure (Timed L)} {i : Axis}

theorem restrict_loss {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    (hi : MeasureTheory.Integrable f ν) (hn : ∀ x, 0 ≤ f x)
    {G A : Set Ω} (hg : MeasurableSet G) (ha : MeasurableSet A) :
    0 ≤ (∫ z in G, f z ∂ν) - (∫ z in G ∩ A, f z ∂ν) ∧
    (∫ z in G, f z ∂ν) - (∫ z in G ∩ A, f z ∂ν) ≤
      (∫ z, f z ∂ν) - ∫ z in A, f z ∂ν := by
  rw [← setIntegral_sdiff (hg.inter ha) hi.integrableOn Set.inter_subset_left,
    ← setIntegral_univ (μ := ν) (f := f),
    ← setIntegral_sdiff ha hi.integrableOn (Set.subset_univ _)]
  refine ⟨integral_nonneg hn,setIntegral_mono_set hi.integrableOn (ae_of_all _ hn) ?_⟩
  exact ae_of_all _ fun _ h => ⟨Set.mem_univ _,fun ha => h.2 ⟨h.1,ha⟩⟩

theorem restrict_zero {G : Set (Timed L)} (hg : MeasurableSet G)
    (μ : Measure (Timed L)) (i : Axis) :
    (∫ z in G ∩ {z | pathOpposed i z.1}, pathCross i z.1 ∂μ) =
      -(∫ z in G ∩ {z | pathOpposed i z.1}, pathSelf i z.1 ∂μ) := by
  rw [← integral_neg]
  refine setIntegral_congr_fun (hg.inter (preimage_timed _)) fun z hz => ?_
  have h : pathSelf i z.1 + pathCross i z.1 = totalTurns i z.1 ^ 2 :=
    quad_split (cycles z.1.1) (pathTurns i z.1)
  rw [hz.2.1 i,zero_pow (by decide : 2 ≠ 0)] at h
  linarith only [h]

theorem restrict_square (hi : MeasureTheory.Integrable (fun z => pathSelf i z.1) μ)
    (hj : MeasureTheory.Integrable (fun z => pathCross i z.1) μ)
    (G : Set (Timed L)) :
    (∫ z in G, pathSelf i z.1 ∂μ) + (∫ z in G, pathCross i z.1 ∂μ) =
      ∫ z in G, totalTurns i z.1 ^ 2 ∂μ := by
  rw [← integral_add hi.integrableOn hj.integrableOn]
  exact integral_congr_ae (ae_of_all _ fun z => quad_split (cycles z.1.1) (pathTurns i z.1))

theorem restrict_total (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (i : Axis) (G : Set (Timed L)) :
    let ν := timedGibbs L U t β
    let x := ∫ z in G, pathSelf i z.1 ∂ν
    let y := ∫ z in G, pathCross i z.1 ∂ν
    MeasureTheory.Integrable (fun z => pathSelf i z.1) ν ∧
    x+y = (∫ z in G, totalTurns i z.1 ^ 2 ∂ν) ∧ 0 ≤ x+y ∧
    x+y ≤ timedI L U t β i + timedJ L U t β i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := timed_law L hl U t β hu ht hb
  obtain ⟨_,_,hi,hj,hw,he,_⟩ := h i
  dsimp only
  rw [restrict_square hi hj,he]
  exact ⟨hi,rfl,integral_nonneg (fun z => sq_nonneg _),
    setIntegral_le_integral hw (ae_of_all _ fun _ => sq_nonneg _)⟩

end Mott.Wind.Time
