module

public import Winding.RecordLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A bounded reading of the winding on the individual cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Recorder
set_option synthInstance.maxSize 512

def waves (t : ℝ) : Recorder where
  read x :=
    !![Real.cos (t*x), Real.sin (t*x), 1 - Real.cos (t*x);
      -Real.sin (t*x), Real.cos (t*x), Real.sin (t*x);
      0, 0, 1]
  zero := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  add x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_succ,mul_add,Real.cos_add,Real.sin_add]
    all_goals ring

@[simp] theorem waves_read (t x : ℝ) : (waves t).read x 0 2 = 1 - Real.cos (t*x) := rfl

theorem waves_pos (t x : ℝ) : 0 ≤ (waves t).read x 0 2 :=
  sub_nonneg.mpr (Real.cos_le_one _)

theorem waves_le (t x : ℝ) : (waves t).read x 0 2 ≤ 2 := by
  rw [waves_read]
  linarith only [Real.neg_one_le_cos (t*x)]

theorem waves_small (t x : ℝ) : (waves t).read x 0 2 ≤ |t| * |x| := by
  rw [waves_read,← abs_mul,← abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one (t*x)))]
  simpa only [Real.cos_zero,zero_sub,abs_neg] using Real.abs_cos_sub_cos_le 0 (t*x)

end Mott.Wind.Recorder
