module

public import Winding.TimeMeasurable
public import Winding.Duhamel
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Recovering the ordered Duhamel integral by Tonelli on each simplex -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

theorem ordered_nonneg (ht : 0 ≤ t) (hb : 0 ≤ β) (U : ℝ) (x : Named L)
    (v : List (Hop L)) : 0 ≤ ordered U t β x v := by
  induction v generalizing x β with
  | nil => exact (Real.exp_pos _).le
  | cons e v ih =>
    rw [ordered]
    split
    · refine intervalIntegral.integral_nonneg hb fun u hu => ?_
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le ht) (ih hu.1 _)
    exact le_rfl

theorem peel (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, f u) = ∫⁻ a : ℝ, ∫⁻ v : Fin n → ℝ, f (Fin.cons a v) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  refine (h.lintegral_comp hf).symm.trans ?_
  refine (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin n → ℝ)))
    _ (hf.comp h.measurable).aemeasurable).trans ?_
  simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_zero,Fin.zero_succAbove,cast_eq]

theorem clock_integral (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 ≤ β)
    (x : Named L) (v : List (Hop L)) :
    (∫⁻ u, ENNReal.ofReal (clocks U t β x v u)) = ENNReal.ofReal (ordered U t β x v) := by
  induction v generalizing x β with
  | nil =>
    have h : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
    simp only [clocks,ordered,List.length_nil,lintegral_const,h,mul_one]
  | cons e v ih =>
    have hm : Measurable (clocks U t β x (e::v)) :=
      clocks_measurable U t x _ measurable_const (u := fun u => u) (fun j => measurable_pi_apply j)
    refine (peel (n := v.length) _ hm.ennreal_ofReal).trans ?_
    rw [ordered]
    split
    next he =>
      let g := fun a : ℝ => Real.exp (-(β-a)*U*potential (occupation x)) *
        t * ordered U t a (updateLabel x e) v
      have hi : IntegrableOn g (Set.Ioo 0 β) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
          (holds_integrable hu ht β x e v)).mono_set Set.Ioo_subset_Ioc_self
      have hn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 β)] g := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le ht) (ordered_nonneg ht ha.1.le _ _ _)
      rw [intervalIntegral.integral_of_le hb,integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hi hn,← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun a => ?_
      by_cases h : a ∈ Set.Ioo (0:ℝ) β
      · rw [Set.indicator_of_mem h]
        have hc : 0 ≤ Real.exp (-(β-a)*U*potential (occupation x)) * t :=
          mul_nonneg (Real.exp_pos _).le ht
        simp only [clocks,he,true_and,Fin.cons_zero,Fin.cons_succ,h.1,h.2,↓reduceIte,
          ENNReal.ofReal_mul hc,g]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ih h.1.le]
      rw [Set.indicator_of_notMem h]
      simp only [Set.mem_Ioo] at h
      simp [clocks,he,h]
    next he => simp [clocks,he]

theorem stamp_integral (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) (p : Spec.Path L) :
    (∫⁻ u : Times p, ENNReal.ofReal (stampDensity U t β ⟨p,u⟩)) =
      ENNReal.ofReal (pathMass U t β p) := by
  have hz := Z_pos L (div_nonneg ht hu.le) (mul_nonneg hb.le hu.le)
  have hc : 0 ≤ (Nat.factorial (L^3) * Z L (t/U) (β*U))⁻¹ := by positivity
  simp only [stampDensity,pathMass]
  split
  · rw [div_eq_inv_mul (ordered U t β p.2.1 p.2.2)]
    simp only [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,clock_integral hu ht hb.le]
  simp

end Mott.Wind.Time
