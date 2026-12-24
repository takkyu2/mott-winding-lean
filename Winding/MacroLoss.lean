module

public import Winding.MacroPairPoint
public import Winding.MacroUniform

/-! # Retaining the linear integral on the simultaneous event -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter MeasureTheory
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec
variable {L : ℕ} {U t β s δ b a p K : ℝ} {i : Axis} {μ : Measure (Timed L)}

theorem below_loss [IsProbabilityMeasure μ] (hl : 0 < L) (hd : 0 < δ)
    (hi : MeasureTheory.Integrable (fun z => macroSelf δ i z.1) μ) :
    (∫ z, macroSelf δ i z.1 ∂μ) - (∫ z in macroEvent L δ b i, macroSelf δ i z.1 ∂μ)
      ≤ (b^2/δ)*L := by
  have hm := macro_measurable L δ b i
  rw [← setIntegral_univ (μ := μ) (f := fun z => macroSelf δ i z.1),
    ← setIntegral_sdiff hm hi.integrableOn (Set.subset_univ _)]
  have hn : 0 ≤ (b^2/δ)*L := by positivity
  refine (setIntegral_mono_on hi.integrableOn (integrable_const ((b^2/δ)*(L:ℝ))).integrableOn
    (MeasurableSet.univ.diff hm) fun z hz => below_sqrt hl hd hz.2).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_of_le_one_left hn ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp))

theorem opposed_gain [IsProbabilityMeasure μ] (hl : 0 < L) (hd : 0 < δ)
    (hi : MeasureTheory.Integrable (fun z => macroSelf δ i z.1) μ)
    (hj : MeasureTheory.Integrable (fun z => pathSelf i z.1) μ)
    (hm : a*L ≤ ∫ z, macroSelf δ i z.1 ∂μ) (hk : b^2/δ ≤ a/4)
    (he : (∫ z, pathSelf i z.1 ∂μ) -
      (∫ z in {z | pathOpposed i z.1}, pathSelf i z.1 ∂μ) ≤ a/4*L) :
    a/2*L ≤ ∫ z in macroOpposed L δ b i, macroSelf δ i z.1 ∂μ := by
  have ho : MeasurableSet {z : Timed L | pathOpposed i z.1} := preimage_timed _
  have hx : (∫ z, macroSelf δ i z.1 ∂μ) -
      (∫ z in {z | pathOpposed i z.1}, macroSelf δ i z.1 ∂μ) ≤ a/4*L := by
    refine le_trans ?_ he
    rw [← setIntegral_univ (μ := μ) (f := fun z => macroSelf δ i z.1),
      ← setIntegral_sdiff ho hi.integrableOn (Set.subset_univ _),
      ← setIntegral_univ (μ := μ) (f := fun z => pathSelf i z.1),
      ← setIntegral_sdiff ho hj.integrableOn (Set.subset_univ _)]
    exact integral_mono hi.integrableOn hj.integrableOn (fun _ => macro_le _ _ _)
  have h₁ := (below_loss (b := b) hl hd hi).trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
  have h₂ := (restrict_loss hi (fun _ => macro_nonneg _ _ _) (macro_measurable L δ b i) ho).2.trans hx
  unfold macroOpposed
  linarith only [hm,h₁,h₂]

end Mott.Wind.Time
