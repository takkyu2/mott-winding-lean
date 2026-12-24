module

public import Winding.LevelShare

/-! # The price of the parent term is the section mass of the rootless daughter -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}
variable {δ w : ℝ}
open Probe

theorem shared_lower (hL : 0 < L) (hH : 0 ≤ H) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1) (δ : ℝ) (n : ℕ)
    (hx : ∑ k ∈ range n, test (level L k) x ^ 2 ≤ 4*v^2)
    (h₁ : w - y^2/(L+H) * (6*v) ≤ signal L H x y n)
    (h₂ : w - y^2/(L+H) * (6*v) ≤ signal L H 0 y n) :
    (a+b)*w - 10*v * (y^2/(L+H)) - 4*v*b ≤ shared δ a b L H x y n := by
  rw [shared_identity,plain_zero]
  have he := mul_le_mul_of_nonneg_left (correction_upper hL hH hv n x y hx) hb
  refine le_trans ?_ (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left h₁ (share_pos δ ha hb))
    (mul_le_mul_of_nonneg_left h₂ (share_pos δ hb ha))) he)
  rw [← add_mul,share_sum]
  have h₃ : 0 ≤ v*(y^2/(L+H)) := by positivity
  linarith only [mul_le_mul_of_nonneg_right ht h₃,
    mul_le_mul_of_nonneg_right (by linarith : b ≤ 1) h₃]

theorem shared_global (hL : 0 < L) (hH : 0 ≤ H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1) (δ : ℝ) (n : ℕ) (x y : ℝ) :
    -(10 * (y^2/(L+H))) - 4*b ≤ shared δ a b L H x y n := by
  have hh (z : ℝ) : 0 - y^2/(L+H) * (6*1) ≤ signal L H z y n := by
    simpa only [zero_sub,mul_one] using signal_global hL hH n z y
  simpa using shared_lower hL hH zero_lt_one ha hb ht δ n
    ((test_sum hL n x).trans (by norm_num)) (hh x) (hh 0)

theorem shared_gain (hL : 0 < L) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1) (δ : ℝ)
    (hv : 0 < v) (hv' : v ≤ 1) (hx : x^2 ≤ v^2*L)
    (hn : width L R ≤ level L n) (y : ℝ) :
    (a+b)*(cappedSquare R y / price L R H) - 10*v * (y^2/(L+H)) - 4*v*b ≤
      shared δ a b L H x y (n+1) := by
  refine shared_lower hL hH hv ha hb ht δ (n+1) ?_
    (signal_gain hL hH hR hv hv' hx hn y)
    (signal_gain hL hH hR hv hv' ((by simpa using sq_nonneg x : (0:ℝ)^2 ≤ x^2).trans hx) hn y)
  refine (test_small hL _ _).trans ?_
  rw [div_le_iff₀ hL,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

end Mott.Wind.Level
