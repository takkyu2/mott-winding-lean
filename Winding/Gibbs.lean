module

public import Winding.MeasureStatement
public import Winding.Physical

/-! # Integration on the full countable sum of history spaces -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec MeasureTheory
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C K b q : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  {P : Sample L → Prop} {f : Sample L → E} {u : E}

theorem gibbs_probability (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) :
    IsProbabilityMeasure (gibbs L r B) := by
  have hs := probability L hr hb
  refine ⟨?_⟩
  rw [gibbs,Measure.sum_apply_of_countable]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z : Sample L => show 0 ≤ density r B z from mass_nonneg hr hb z.2)
    hs.summable,hs.tsum_eq,ENNReal.ofReal_one]

theorem gibbs_singleton (hr : 0 ≤ r) (hb : 0 ≤ B) (z : Sample L) :
    (gibbs L r B).real {z} = density r B z := by
  rw [measureReal_def,gibbs,Measure.sum_smul_dirac_singleton,
    ENNReal.toReal_ofReal (show 0 ≤ density r B z from mass_nonneg hr hb _)]

omit [CompleteSpace E] in
theorem gibbs_integrable (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hf : Summable fun z => density r B z • f z) :
    MeasureTheory.Integrable f (gibbs L r B) := by
  unfold gibbs
  refine integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) ?_
  have hd (z : Sample L) : 0 ≤ density r B z := mass_nonneg hr hb _
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hd _),
    ENNReal.toReal_ofReal (hd _)] using hf.norm

theorem gibbs_integral (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hs : HasSum (fun z => density r B z • f z) u) :
    MeasureTheory.Integrable f (gibbs L r B) ∧ (∫ z, f z ∂gibbs L r B) = u := by
  have h := gibbs_integrable hr hb hs.summable
  refine ⟨h,?_⟩
  rw [integral_countable h]
  simp only [gibbs_singleton hr hb,hs.tsum_eq]

theorem gibbs_real {g : Sample L → ℝ} (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hs : HasSum (fun z => density r B z * g z) q) :
    MeasureTheory.Integrable g (gibbs L r B) ∧ (∫ z, g z ∂gibbs L r B) = q :=
  gibbs_integral (f := g) hr hb hs

theorem gibbs_set {g : Sample L → ℝ} [DecidablePred P] (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hs : HasSum (fun z => if P z then density r B z * g z else 0) q) :
    (∫ z in {z | P z}, g z ∂gibbs L r B) = q := by
  rw [← integral_indicator (show MeasurableSet {z | P z} from trivial)]
  refine (gibbs_real hr hb ?_).2
  simp only [Set.indicator,Set.mem_ofPred_eq,mul_ite,mul_zero]
  exact hs

theorem gibbs_event [DecidablePred P] (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hs : HasSum (fun z => if P z then density r B z else 0) q) :
    (gibbs L r B).real {z | P z} = q := by
  rw [← setIntegral_one_eq_measureReal]
  refine gibbs_set (P := P) hr hb ?_
  simpa only [mul_one] using hs

end Mott.Wind
