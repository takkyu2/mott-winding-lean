module

public import Mott.Gibbs
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # First-order single-step kernels give the exact matrix exponential
No commutation between the approximate step and the generator is needed. -/

@[expose] public section
noncomputable section

open Filter NormedSpace
open scoped Topology

namespace Mott

variable {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem pow_perturb {a b : A} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hR : 1 ≤ R) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ * R ^ n := by
  have hp : 0 ≤ R := zero_le_one.trans hR
  induction n with
  | zero => simp
  | succ n ih =>
    have he : a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    rw [he]
    calc
      _ ≤ ‖(a ^ n - b ^ n) * a‖ + ‖b ^ n * (a - b)‖ := norm_add_le _ _
      _ ≤ n * ‖a - b‖ * R ^ n * R + R ^ n * ‖a - b‖ * R := by
        gcongr
        · exact (norm_mul_le _ _).trans (mul_le_mul ih ha (norm_nonneg _) (by positivity))
        · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
            ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hb n))
            (norm_nonneg _)).trans (le_mul_of_one_le_right (by positivity) hR))
      _ = _ := by push_cast; rw [pow_succ]; ring

omit [NormOneClass A] [CompleteSpace A] in
theorem slope_nat {f : ℝ → A} {B : A} (hf : HasDerivAt f B 0) (h : f 0 = 1) :
    Tendsto (fun n : ℕ => (n : ℝ) • (f (1 / n) - 1)) atTop (𝓝 B) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Set.mem_Ioi.mpr (by positivity)
  simpa only [Function.comp_def, h, zero_add, one_div, inv_inv] using
    hf.tendsto_slope_zero_right.comp ht

omit [CompleteSpace A] in
theorem step_eventually_bound {f : ℝ → A} {B : A} (hf : HasDerivAt f B 0) (h : f 0 = 1) :
    ∀ᶠ n : ℕ in atTop, ‖f (1 / n)‖ ≤ Real.exp ((‖B‖ + 1) / n) := by
  filter_upwards [eventually_gt_atTop 0, (slope_nat hf h).norm.eventually_lt_const
    (by linarith : ‖B‖ < ‖B‖ + 1)] with n hn he
  simp only [norm_smul, Real.norm_natCast] at he
  have h1 := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
    (by rw [mul_comm]; exact he.le : ‖f (1 / n) - 1‖ * (n : ℝ) ≤ ‖B‖ + 1)
  apply le_trans _ (Real.add_one_le_exp _)
  have hx := norm_add_le (f (1 / n) - 1) (1 : A)
  rw [sub_add_cancel, norm_one] at hx
  exact hx.trans (add_le_add_left h1 _)

theorem product_limit [NormedAlgebra ℚ A] {f : ℝ → A} {B : A} (hf : HasDerivAt f B 0) (h : f 0 = 1) :
    Tendsto (fun n : ℕ => f (1 / n) ^ n) atTop (𝓝 (exp B)) := by
  let g := fun t : ℝ => exp (t • B)
  have h0 : g 0 = 1 := by simp [g]
  have hg : HasDerivAt g B 0 := by simpa [g] using hasDerivAt_exp_smul_const B (0 : ℝ)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * ‖f (1 / n) - g (1 / n)‖ *
      Real.exp (‖B‖ + 1)) atTop (𝓝 0) := by
    have hz := ((slope_nat hf h).sub (slope_nat hg h0)).norm.mul_const (Real.exp (‖B‖ + 1))
    simpa only [sub_self, norm_zero, zero_mul, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_natCast] using hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0, step_eventually_bound hf h,
    step_eventually_bound hg h0] with n hn ha hb
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have he : g (1 / n) ^ n = exp B := by
    rw [show g (1 / n) = exp (((1 : ℝ) / n) • B) by rfl, ← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_one_div_cancel hn', one_smul]
  have hh := pow_perturb ha hb (Real.one_le_exp_iff.mpr (by positivity)) n
  rwa [he, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn'] at hh

end Mott
