module

public import Winding.MacroPairStatement
public import Winding.MacroTransfer
public import Winding.WaveTime
public import Winding.RestrictedSplit

/-! # A path with no large macroscopic winding and the exact neutral cross term -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter MeasureTheory
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec
variable {L : ℕ} {U t β s δ b a p K : ℝ} {i : Axis} {μ : Measure (Timed L)}

theorem below_sqrt (hl : 0 < L) (hd : 0 < δ)
    {z : Timed L} (h : z ∉ macroEvent L δ b i) :
    macroSelf δ i z.1 ≤ (b^2/δ) * L := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ δ]
  have he := Recorder.charge_count (pow_pos hl 3) z.1.1 hd.le
    (fun A => pathTurns i z.1 A ^ 2) (show (0:ℝ) ≤ b^2*L by positivity) (by
      intro A ha ha'
      rw [Nat.cast_pow] at ha'
      have hh : |pathTurns i z.1 A| < b * Real.sqrt L :=
        lt_of_not_ge (fun h' => h ⟨A,ha,ha',h'⟩)
      have hc := pow_le_pow_left₀ (abs_nonneg _) hh.le 2
      rwa [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hc)
  simpa only [macroSelf,sum_filter,Recorder.sizeCut,Nat.cast_pow,ite_mul,one_mul,zero_mul] using he

theorem neutral_pair {x : Spec.Path L} (hn : pathNeutral x) (δ : ℝ) (i : Axis) :
    macroCross δ i x = -macroSelf δ i x := by
  rw [macroCross,macroSelf,← sum_neg_distrib]
  refine sum_congr rfl fun A ha => ?_
  have h := hn i
  rw [totalTurns,← add_sum_erase _ _ (mem_filter.mp ha).1] at h
  rw [← mul_sum,eq_neg_of_add_eq_zero_left (add_comm .. |>.trans h),mul_neg,sq]

theorem opposed_pair (hi : MeasureTheory.Integrable (fun z => macroSelf δ i z.1) μ) (b : ℝ) :
    MeasureTheory.IntegrableOn (fun z => macroCross δ i z.1) (macroOpposed L δ b i) μ ∧
    (∫ z in macroOpposed L δ b i, macroCross δ i z.1 ∂μ) =
      -(∫ z in macroOpposed L δ b i, macroSelf δ i z.1 ∂μ) := by
  have hm : MeasurableSet (macroOpposed L δ b i) :=
    (macro_measurable _ _ _ _).inter (preimage_timed _)
  have he : (fun z : Timed L => macroCross δ i z.1) =ᵐ[μ.restrict (macroOpposed L δ b i)]
      fun z => -macroSelf δ i z.1 :=
    (ae_restrict_iff' hm).mpr (ae_of_all _ fun _ hz => neutral_pair hz.2.1 _ _)
  rw [← integral_neg]
  exact ⟨hi.neg.integrableOn.congr he.symm,integral_congr_ae he⟩

end Mott.Wind.Time
