module

public import Winding.PathStatement
public import Winding.OrderedTime
public import Winding.Integrals

/-! # Ordered hop sequences with the physical twisted free energy -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {r B β U t : ℝ} {x y : Named L} {v w : List (Hop L)}

open MeasureTheory

theorem record_measurable (L : ℕ) : Measurable (record (L := L)) :=
  fun _ _ => trivial

theorem path_event (L : ℕ) (U t β : ℝ) (P : Spec.Path L → Prop) :
    (pathGibbs L U t β).real {p | P p} =
      (gibbs L (t/U) (β*U)).real {z | P (record z)} := by
  rw [measureReal_def,pathGibbs,Measure.map_apply (record_measurable L) (by trivial)]
  rfl

theorem pushed (r B : ℝ) (f : Spec.Path L → ℝ) (g : Sample L → ℝ)
    (he : ∀ z, f (record z) = g z) (hg : MeasureTheory.Integrable g (gibbs L r B)) :
    MeasureTheory.Integrable f ((gibbs L r B).map record) ∧
      (∫ p, f p ∂((gibbs L r B).map record)) = ∫ z, g z ∂gibbs L r B := by
  have hm : Measurable f := fun _ _ => trivial
  have h := (record_measurable L).aemeasurable (μ := gibbs L r B)
  rw [integrable_map_measure hm.aestronglyMeasurable h,integral_map h hm.aestronglyMeasurable]
  simp only [Function.comp_def,he]
  exact ⟨hg,trivial⟩

theorem magnetic_free (L : ℕ) (hu : 0 < U) (t β : ℝ) (i : Axis) :
    magneticFree L U t β i = free L U (t/U) β i := by
  ext φ
  rw [magneticFree,magnetic_scale L hu,free,traceφ]

theorem path_law : Spec.PathLaw := by
  intro L hl U t β hu ht hb
  have hr := div_nonneg ht hu.le
  have hB := (mul_pos hb hu).le
  refine ⟨(Measure.isProbabilityMeasure_map_iff (record_measurable L).aemeasurable).mpr
    (gibbs_probability L hr hB),fun p => ?_,fun σ => ?_,fun i => ?_⟩
  · rw [pathGibbs,measureReal_def,Measure.map_apply (record_measurable L) (by trivial)]
    exact path_marginal hu ht hb.le p
  · rw [path_event L U t β (fun p => p.1 = σ)]
    exact gibbs_marginal hr hB σ
  obtain ⟨_,_,_,_,_,hi,hj,_,hI,hJ,hw,hd,_⟩ := integral_law L hl U t β hu ht hb i
  obtain ⟨hx,hx'⟩ := pushed _ _ (pathSelf i) (withinCycle i) (fun z => record_self z i) hi
  obtain ⟨hy,hy'⟩ := pushed _ _ (pathCross i) (betweenCycles i) (fun z => record_cross z i) hj
  have hX : pathI L U t β i = I L (t/U) (β*U) i := hx'.trans hI
  have hY : pathJ L U t β i = J L (t/U) (β*U) i := hy'.trans hJ
  have hs : (fun p : Spec.Path L => totalTurns i p ^ 2) = pathSelf i + pathCross i := by
    funext p
    exact (quad_split (cycles p.1) (pathTurns i p)).symm
  have h := response hl hu hr hb i
  dsimp only
  refine ⟨hX,hY,hx,hy,?_,?_,?_,?_,?_⟩
  · rw [hs]; exact hx.add hy
  · rw [hs]
    exact (integral_add' hx hy).symm
  · rw [magnetic_free L hu]
    exact h.1
  · rw [magnetic_free L hu,hX,hY,split L hr hB]
    exact h.2
  rw [hX,hY]
  exact hw.trans hd

end Mott.Wind.Time
