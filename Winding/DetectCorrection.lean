module

public import Winding.SectorExposure
public import Winding.LevelLong

/-! # Paying for mass loss uniformly, even for a highly charged parent -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}

theorem wide_correction (hL : 0 < L) (hH : 0 ≤ H) (hv : 0 < v) (n : ℕ) (x y : ℝ) :
    correction L H x y n ≤ 2*v + (4/v)*(y^2/(L+H)) := by
  have hh (d : ℝ) :
      test d x * (amp d H * y) ≤ v * test d x ^ 2 + y^2 / v * amp d H ^ 2 := by
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hv]
    linarith only [sq_nonneg (v*test d x-amp d H*y),sq_nonneg (v*test d x+amp d H*y)]
  refine (sum_le_sum (s := range n) fun k _ => hh (level L k)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (test_sum hL n x) hv.le)
    (mul_le_mul_of_nonneg_left (amp_sum hL hH n) (by positivity : 0 ≤ y^2/v))).trans_eq ?_
  ring

theorem wide_share (hL : 0 < L) (hH : 0 ≤ H) (hv : 0 < v) (hv' : v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1) (δ : ℝ) (n : ℕ) (x y : ℝ) :
    -(10/v) * (y^2/(L+H)) - 4*v*b ≤ shared δ a b L H x y n := by
  rw [shared_identity,plain_zero]
  have he := mul_le_mul_of_nonneg_left (wide_correction hL hH hv n x y) hb
  apply le_trans _ (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (signal_global hL hH n x y) (share_pos δ ha hb))
    (mul_le_mul_of_nonneg_left (signal_global hL hH n 0 y) (share_pos δ hb ha))) he)
  rw [← add_mul,share_sum]
  have h₀ : 0 ≤ y^2/(L+H) := by positivity
  have h₁ : b ≤ 1 := by linarith
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ y^2/(L+H) * 6 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 4/v*(y^2/(L+H)) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hv).mpr
    (show 1*v ≤ 1 by simpa)) h₀
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ ⊢
  linarith only [h₂,h₃,h₄,mul_nonneg hv.le hb]

theorem narrow_share (hL : 0 < L) (hH : 0 ≤ H) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1) (δ : ℝ) (n : ℕ)
    (hx : x^2 ≤ v^2*L) (y : ℝ) :
    -(10*v) * (y^2/(L+H)) - 4*v*b ≤ shared δ a b L H x y n := by
  have hh (u : ℝ) (hu : u^2 ≤ v^2*L) :
      0 - y^2/(L+H) * (6*v) ≤ signal L H u y n :=
    (sub_le_sub_right (bonus_nonneg hL hH u y n) _).trans (signal_small hL hH hv _ _ hu)
  have hs : ∑ k ∈ range n, test (level L k) x ^ 2 ≤ 4*v^2 := by
    refine (test_small hL _ _).trans ?_
    rw [div_le_iff₀ hL,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have h₀ : (0:ℝ)^2 ≤ v^2*L := by rw [zero_pow (by decide)]; positivity
  simpa only [mul_zero,zero_sub,neg_mul] using
    shared_lower hL hH hv ha hb ht δ n hs (hh x hx) (hh 0 h₀)

end Mott.Wind.Detect
