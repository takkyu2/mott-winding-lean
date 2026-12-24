module

public import Winding.MacroStatement
public import Winding.TimedEvent

/-! # Length selection on actual hop times -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {U t β δ b : ℝ}

theorem macro_nonneg (δ : ℝ) (i : Axis) (p : Spec.Path L) :
    0 ≤ macroSelf δ i p := sum_nonneg fun _ _ => sq_nonneg _

theorem macro_le (δ : ℝ) (i : Axis) (p : Spec.Path L) :
    macroSelf δ i p ≤ pathSelf i p :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem record_macro (δ : ℝ) (i : Axis) (z : Sample L) :
    macroSelf δ i (record z) =
      ∑ A ∈ (cycles z.2.1).filter (fun A => δ * (L:ℝ)^3 ≤ A.card),
        turns i z.2.2.2 A ^ 2 := by
  simp only [macroSelf,record_turn]
  rfl

theorem macro_integrable (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (δ : ℝ) (i : Axis) :
    MeasureTheory.Integrable (fun z : Timed L => macroSelf δ i z.1) (timedGibbs L U t β) := by
  obtain ⟨_,_,hi,_⟩ := (path_law L hl U t β hu ht hb).2.2.2 i
  have hm : Measurable (macroSelf (L := L) δ i) := fun _ _ => trivial
  refine (transfer hl hu ht hb _ (hi.mono hm.aestronglyMeasurable ?_)).1
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (macro_nonneg _ _ _),
      Real.norm_of_nonneg ((macro_nonneg δ i p).trans (macro_le δ i p))]
    exact macro_le δ i p

theorem macro_measurable (L : ℕ) (δ b : ℝ) (i : Axis) :
    MeasurableSet (macroEvent L δ b i) :=
  preimage_timed fun p => ∃ A ∈ cycles p.1,
    δ * (L:ℝ)^3 ≤ A.card ∧ b * Real.sqrt L ≤ |pathTurns i p A|

theorem macro_at (hb : 0 ≤ b) (i : Axis) {z : Timed L} (hz : z ∈ macroEvent L δ b i) :
    b^2 * L ≤ macroSelf δ i z.1 := by
  obtain ⟨A,hA,ha,hw⟩ := hz
  have h := pow_le_pow_left₀ (mul_nonneg hb (Real.sqrt_nonneg _)) hw 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),sq_abs] at h
  exact h.trans (single_le_sum (f := fun B => pathTurns i z.1 B ^ 2)
    (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨hA,ha⟩))

theorem macro_lower (hb : 0 ≤ b) (i : Axis) (μ : Measure (Timed L)) [IsFiniteMeasure μ]
    (hi : MeasureTheory.Integrable (fun z : Timed L => macroSelf δ i z.1) μ) :
    μ.real (macroEvent L δ b i) * (b^2 * L) ≤ ∫ z, macroSelf δ i z.1 ∂μ := by
  let A := macroEvent L δ b i
  have hm : MeasurableSet A := macro_measurable _ _ _ _
  calc
    _ = ∫ _ in A, b^2 * (L:ℝ) ∂μ := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ z in A, macroSelf δ i z.1 ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hm
        (fun _ h => macro_at hb i h)
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => macro_nonneg _ _ _)

theorem macro_moment_of_winding (h : MacroWinding) : MacroMoment := by
  obtain ⟨s₀,h₀,hs⟩ := h
  refine ⟨s₀,h₀,fun s h => ?_⟩
  obtain ⟨R,d,k,p,L₀,hR,hd,hk,hp,hL,h⟩ := hs s h
  refine ⟨R,d,p*k^2,L₀,hR,hd,by positivity,hL,fun L hl U t β hu ht hb he hr => ?_⟩
  obtain ⟨hμ,h'⟩ := h L hl U t β hu ht hb he hr
  let := hμ
  refine ⟨hμ,fun i => ?_⟩
  have hi := macro_integrable (by omega : 0 < L) hu ht.le hb d i
  refine ⟨hi,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (h' i).2 (by positivity)).trans (macro_lower hk.le i _ hi)

end Mott.Wind.Time
