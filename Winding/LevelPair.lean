module

public import Winding.LevelTest

/-! # The signed response of the bounded test at a single split -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}

def response (d H x y : ℝ) := (test d x - test d (x-y)) * (amp d H * y)
def reward (d H x y : ℝ) := y^2 / (d+H) * (bias d (x^2) * bias d ((x-y)^2))

theorem response_split (hd : 0 < d) (hH : 0 ≤ H) (x y : ℝ) :
    response d H x y = reward d H x y - y^2/(d+H) * (test d x * test d (x-y)) := by
  unfold response reward test amp bias
  have hs := Real.sq_sqrt hd.le
  field_simp
  ring_nf
  simp only [hs]
  ring

theorem reward_nonneg (hd : 0 < d) (hH : 0 ≤ H) (x y : ℝ) : 0 ≤ reward d H x y :=
  mul_nonneg (by positivity)
    (mul_nonneg (bias_nonneg hd (sq_nonneg _)) (bias_nonneg hd (sq_nonneg _)))

theorem response_bound (hL : 0 < L) (hH : 0 ≤ H) (v : ℝ) (hv : 0 < v) (k : ℕ) (x y : ℝ) :
    reward (level L k) H x y - y^2/(L+H) *
      (test (level L k) x ^ 2 / v + v * test (level L k) (x-y) ^ 2)
        ≤ response (level L k) H x y := by
  rw [response_split (level_pos hL k) hH]
  apply sub_le_sub_left
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by have := level_pos hL k; positivity))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (add_le_add_left (level_lower hL k) _)) (by positivity))
  generalize test (level L k) x = a
  generalize test (level L k) (x-y) = b
  field_simp
  nlinarith [sq_nonneg (a-v*b),sq_nonneg (a+v*b)]

end Mott.Wind.Level
