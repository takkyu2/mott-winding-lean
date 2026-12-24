module

public import Winding.TimedStatement

/-! # Borel measurability and nonnegativity on the countable union of time simplices -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

theorem clocks_measurable {α : Type} [MeasurableSpace α] (U t : ℝ)
    (x : Named L) (v : List (Hop L)) {b : α → ℝ} (hb : Measurable b)
    {u : α → Fin v.length → ℝ} (hu : ∀ j, Measurable fun y => u y j) :
    Measurable fun y => clocks U t (b y) x v (u y) := by
  induction v generalizing x b with
  | nil => simp only [clocks]; fun_prop
  | cons e v ih =>
    by_cases h : x e.2 = src e.1
    · simp only [clocks,h,true_and]
      refine Measurable.ite ((measurableSet_lt measurable_const (hu 0)).inter
        (measurableSet_lt (hu 0) hb)) (Measurable.mul ?_ ?_) measurable_const
      · have := hu 0
        fun_prop
      exact ih (updateLabel x e) (hu 0) (u := fun y j => u y j.succ) (fun j => hu j.succ)
    simp only [clocks,h,false_and,ite_false]
    exact measurable_const

theorem clocks_nonneg (ht : 0 ≤ t) (U β : ℝ) (x : Named L) (v : List (Hop L))
    (u : Fin v.length → ℝ) : 0 ≤ clocks U t β x v u := by
  induction v generalizing x β with
  | nil => exact (Real.exp_pos _).le
  | cons e v ih =>
    simp only [clocks]
    split
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le ht) (ih _ _ _)
    exact le_rfl

theorem over_path (p : Spec.Path L) : Measurable (Sigma.mk (β := Times) p) :=
  Measurable.of_le_map (iInf_le (fun a : Spec.Path L =>
    (inferInstance : MeasurableSpace (Times a)).map (Sigma.mk (β := Times) a)) p)

theorem timed_measurable {α : Type} [MeasurableSpace α] {f : Timed L → α}
    (h : ∀ p : Spec.Path L, Measurable fun u : Times p => f ⟨p,u⟩) : Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun p => h p hs

theorem forget_measurable (L : ℕ) : Measurable (Sigma.fst : Timed L → Spec.Path L) :=
  timed_measurable fun _ => measurable_const

theorem stamp_measurable (L : ℕ) (U t β : ℝ) :
    Measurable (stampDensity (L := L) U t β) := by
  apply timed_measurable
  intro p
  simp only [stampDensity]
  split
  · exact measurable_const.mul (clocks_measurable U t p.2.1 p.2.2 measurable_const
      (u := fun y => y) (fun j => measurable_pi_apply j))
  exact measurable_const

theorem stamp_nonneg (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) (z : Timed L) :
    0 ≤ stampDensity U t β z := by
  unfold stampDensity
  split
  · have hz := Z_pos L (div_nonneg ht hu.le) (mul_nonneg hb.le hu.le)
    exact mul_nonneg (by positivity) (clocks_nonneg ht _ _ _ _ _)
  exact le_rfl

end Mott.Wind.Time
