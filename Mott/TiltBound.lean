module

public import Mott.Tilt
public import Mott.Curvature

/-! # A mesh estimate of the tilted trace controls the equilibrium stiffness -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace Mott

variable {L n : ℕ} {r β : ℝ}

theorem tilt_winding {d w : ℤ} (hL : 0 < L) (hd : d = L * w) :
    Real.exp L * (w : ℝ) ^ 2 ≤ Real.exp (3 * (d : ℝ)) + Real.exp (-3 * (d : ℝ)) := by
  by_cases hw : w = 0
  · simp only [hw, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  have hw' : (1 : ℝ) ≤ |(w : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |w| from Int.one_le_abs hw)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hh : |(d : ℝ)| = L * |(w : ℝ)| := by
    rw [hd, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (L : ℝ) ≤ |(d : ℝ)| := by rw [hh]; nlinarith
  have h2 : |(w : ℝ)| ≤ |(d : ℝ)| := by rw [hh]; nlinarith
  calc
    _ ≤ Real.exp L * Real.exp |(w : ℝ)| ^ 2 :=
      mul_le_mul_of_nonneg_left (by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (by linarith) (Real.add_one_le_exp _)) _)
        (Real.exp_pos _).le
    _ ≤ Real.exp (3 * |(d : ℝ)|) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith
    _ ≤ _ := by
      rcases le_total 0 (d : ℝ) with h|h
      · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem W₂_le_tilt (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) :
    Real.exp L * W₂ L r β i ≤ tiltRatio L r β i 3 + tiltRatio L r β i (-3) := by
  have hs := (W₂_summable hL hr hb i).hasSum.mul_left (Real.exp L)
  have ht := (displacement_mgf L r β i 3).add (displacement_mgf L r β i (-3))
  apply hasSum_le _ hs ht
  intro n
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  by_cases hh : mass r β h = 0
  · simp [hh]
  rw [mul_left_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (tilt_winding hL (winding_eq h hh i)) (mass_nonneg hr hb h)

theorem stiffness_le_tilt (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 < β) (i : Axis) :
    stiffness L r β i ≤
      (tiltRatio L r β i 3 + tiltRatio L r β i (-3)) / β * Real.exp (-(L : ℝ)) := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hv : W₂ L r β i ≤ L * W₂ L r β i := le_mul_of_one_le_left (W₂_nonneg L hr hb.le i)
    (by exact_mod_cast hL)
  calc
    _ = W₂ L r β i / (β * L) := by unfold stiffness; field_simp
    _ ≤ W₂ L r β i / β := by
      rw [div_le_div_iff₀ (by positivity) hb]; nlinarith [mul_le_mul_of_nonneg_left hv hb.le]
    _ ≤ _ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_div, div_le_div_iff₀ hb (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (W₂_le_tilt hL hr hb.le i) hb.le]

end Mott
