module

public import Winding.MacroResidual

/-! # Integrability and an absolute remainder uniform over first-index restrictions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec MeasureTheory
variable {L : ℕ} {U t β s δ b a p K : ℝ} {i : Axis} {μ : Measure (Timed L)}
  {z : Timed L} {x : Spec.Path L} {A B : Finset (Particle L)}

theorem residual_integrable
    (hi : MeasureTheory.Integrable (fun z => pathSelf i z.1) μ) :
    MeasureTheory.Integrable (fun z => pathResidual i z.1) μ := by
  have hm : Measurable (fun z : Timed L => pathResidual i z.1) :=
    (show Measurable (pathResidual (L := L) i) from fun _ _ => trivial).comp (forget_measurable L)
  refine (hi.const_mul ((L:ℝ)^3)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (residual_nonneg _ _)]
  exact residual_bound _ _

theorem residual_mean
    (hi : MeasureTheory.Integrable (fun z => pathSelf i z.1) μ) :
    (∫ z, pathResidual i z.1 ∂μ) ≤ (L:ℝ)^3 * ((∫ z, pathSelf i z.1 ∂μ) -
      (∫ z in {z | pathOpposed i z.1}, pathSelf i z.1 ∂μ)) := by
  let Z := {z : Timed L | pathOpposed i z.1}
  have hz : MeasurableSet Z := preimage_timed _
  rw [← integral_indicator hz,← integral_sub hi (hi.indicator hz),← integral_const_mul]
  refine integral_mono (residual_integrable hi)
    ((hi.sub (hi.indicator hz)).const_mul _) fun z => ?_
  by_cases h : z ∈ Z
  · rw [Set.indicator_of_mem h,sub_self,mul_zero,residual_zero _ (show pathOpposed i z.1 from h).1]
  rw [Set.indicator_of_notMem h,sub_zero]
  exact residual_bound _ _

theorem residual_control
    (hi : MeasureTheory.Integrable (fun z => macroSelf δ i z.1) μ)
    (hr : MeasureTheory.Integrable (fun z => pathResidual i z.1) μ) :
    MeasureTheory.Integrable (fun z => macroCross δ i z.1) μ ∧
    |(∫ z, macroSelf δ i z.1 ∂μ) + (∫ z, macroCross δ i z.1 ∂μ)| ≤
      ∫ z, pathResidual i z.1 ∂μ := by
  have hm : Measurable (fun z : Timed L => macroSelf δ i z.1 + macroCross δ i z.1) :=
    (show Measurable (fun x : Spec.Path L => macroSelf δ i x + macroCross δ i x)
      from fun _ _ => trivial).comp (forget_measurable L)
  have hv : MeasureTheory.Integrable (fun z => macroSelf δ i z.1 + macroCross δ i z.1) μ := by
    refine hr.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact residual_macro _ _ _
  have hj : MeasureTheory.Integrable (fun z => macroCross δ i z.1) μ := by
    simpa only [Pi.sub_def,add_sub_cancel_left] using hv.sub hi
  refine ⟨hj,?_⟩
  rw [← integral_add hi hj]
  exact abs_integral_le_integral_abs.trans (integral_mono hv.abs hr (fun z => residual_macro _ _ _))

end Mott.Wind.Time
