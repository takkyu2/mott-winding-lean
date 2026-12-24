module

public import Winding.ClockIntegral
public import Winding.PathMeasure

/-! # Projection onto the physical hop records and normalization of the continuous density -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

theorem fibre_lintegral (p : Spec.Path L) {f : Timed L → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in Sigma.fst ⁻¹' ({p} : Set (Spec.Path L)), f z ∂timedBase L) =
      ∫⁻ u : Times p, f ⟨p,u⟩ := by
  have hs := (forget_measurable L) (measurableSet_singleton p)
  rw [← lintegral_indicator hs,timedBase,lintegral_sum_measure,tsum_eq_single p]
  · rw [lintegral_map (hf.indicator hs) (over_path p)]
    simp
  intro q hq
  rw [lintegral_map (hf.indicator hs) (over_path q)]
  simp [hq]

theorem forget_map (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) :
    (timedGibbs L U t β).map Sigma.fst = pathGibbs L U t β := by
  obtain ⟨hp,hm,_⟩ := path_law L hl U t β hu ht hb
  apply Measure.ext_of_singleton
  intro p
  have hs := measurableSet_singleton p
  rw [Measure.map_apply (forget_measurable L) hs,timedGibbs,
    withDensity_apply _ (forget_measurable L hs),
    fibre_lintegral p (stamp_measurable _ _ _ _).ennreal_ofReal,stamp_integral hu ht hb,
    ← hm p,ofReal_measureReal]

theorem forget (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) :
    MeasurePreserving Sigma.fst (timedGibbs L U t β) (pathGibbs L U t β) :=
  ⟨forget_measurable L,forget_map hl hu ht hb⟩

theorem timed_probability (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) :
    IsProbabilityMeasure (timedGibbs L U t β) := by
  apply (Measure.isProbabilityMeasure_map_iff (forget_measurable L).aemeasurable).mp
  rw [forget_map hl hu ht hb]
  exact (path_law L hl U t β hu ht hb).1

theorem density_integral (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) :
    let f := stampDensity (L := L) U t β
    MeasureTheory.Integrable f (timedBase L) ∧ (∫ z, f z ∂timedBase L) = 1 := by
  have h := (timed_probability hl hu ht hb).measure_univ
  rw [timedGibbs,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hn : 0 ≤ᵐ[timedBase L] stampDensity U t β := ae_of_all _ (stamp_nonneg hu ht hb)
  have hm := (stamp_measurable L U t β).aestronglyMeasurable (μ := timedBase L)
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (h.trans_lt ENNReal.one_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm,h,ENNReal.toReal_one]

theorem density_fibre (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) (p : Spec.Path L) :
    (∫ u : Times p, stampDensity U t β ⟨p,u⟩) = pathMass U t β p := by
  have hm : Measurable fun u : Times p => stampDensity U t β ⟨p,u⟩ :=
    (stamp_measurable L U t β).comp (over_path p)
  have hn : 0 ≤ᵐ[volume] fun u : Times p => stampDensity U t β ⟨p,u⟩ :=
    ae_of_all _ fun _ => stamp_nonneg hu ht hb _
  have hp : 0 ≤ pathMass U t β p := by
    rw [← path_marginal hu ht hb.le p]
    exact measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
    stamp_integral hu ht hb,ENNReal.toReal_ofReal hp]

end Mott.Wind.Time
