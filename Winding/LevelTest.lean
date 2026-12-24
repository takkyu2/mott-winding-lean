module

public import Winding.ProbeCap
public import Winding.BoundedField

/-! # Square summable tests and fields on dyadic scales -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}

def level (L : ℝ) (k : ℕ) := L * 2^k
def bias (d x : ℝ) := d / (d + x)
def amp (d H : ℝ) := Real.sqrt d / (d+H)
def test (d x : ℝ) := amp d (x^2) * x

theorem level_pos (hL : 0 < L) (k : ℕ) : 0 < level L k := by unfold level; positivity
@[simp] theorem first (L : ℝ) : level L 0 = L := by simp [level]
theorem next (L : ℝ) (k : ℕ) : level L (k+1) = 2*level L k := by
  unfold level; rw [pow_succ]; ring
theorem level_lower (hL : 0 < L) (k : ℕ) : L ≤ level L k :=
  le_mul_of_one_le_right hL.le (one_le_pow₀ (by norm_num))

theorem bias_nonneg (hd : 0 < d) (hx : 0 ≤ x) : 0 ≤ bias d x := by unfold bias; positivity
theorem bias_le (hd : 0 < d) (hx : 0 ≤ x) : bias d x ≤ 1 :=
  (div_le_one (by positivity : 0 < d+x)).mpr (by linarith)
theorem amp_square (hd : 0 < d) (x : ℝ) : amp d x ^ 2 = d / (d+x)^2 := by
  rw [amp,div_pow,Real.sq_sqrt hd.le]

theorem step (hd : 0 < d) (hH : 0 ≤ H) :
    (amp d H)^2 ≤ 4 * (1/(d+H) - 1/(2*d+H)) := by
  rw [amp_square hd]
  field_simp
  nlinarith

theorem step_weighted (hd : 0 < d) (hH : 0 ≤ H) :
    (amp d H)^2 * H ≤ 2 * (bias (2*d) H - bias d H) := by
  rw [amp_square hd,bias,bias]
  field_simp
  nlinarith

theorem amp_sum (hL : 0 < L) (hH : 0 ≤ H) (n : ℕ) :
    ∑ k ∈ range n, amp (level L k) H ^ 2 ≤ 4 / (L+H) := by
  suffices ∑ k ∈ range n, amp (level L k) H ^ 2 ≤
      4 * (1/(L+H) - 1/(level L n+H)) by
    rw [show 4 / (L+H) = 4 * (1/(L+H)) by ring]
    exact this.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by have hp := level_pos hL n; positivity)) (by norm_num))
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,next]
    linarith only [ih,step (level_pos hL k) hH]

theorem weight_sum (hL : 0 < L) (hH : 0 ≤ H) (n : ℕ) :
    ∑ k ∈ range n, amp (level L k) H ^ 2 * H ≤ 2 := by
  suffices ∑ k ∈ range n, amp (level L k) H ^ 2 * H ≤
      2 * (bias (level L n) H - bias L H) by
    linarith only [this,bias_le (level_pos hL n) hH,bias_nonneg hL hH]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,next]
    linarith only [ih,step_weighted (level_pos hL k) hH]

theorem test_sum (hL : 0 < L) (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, test (level L k) x ^ 2 ≤ 2 := by
  simpa only [test,mul_pow] using weight_sum hL (sq_nonneg x) n

theorem test_small (hL : 0 < L) (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, test (level L k) x ^ 2 ≤ 4*x^2/L := by
  simp only [test,mul_pow,← sum_mul]
  refine (mul_le_mul_of_nonneg_right (amp_sum hL (sq_nonneg x) n) (sq_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) hL (le_add_of_nonneg_right (sq_nonneg _))

end Mott.Wind.Level
