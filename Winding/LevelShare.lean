module

public import Winding.LevelPositive
public import Winding.SectionMass

/-! # Assigning the bounded tests only to long daughters -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}
variable {δ w : ℝ}
open Probe

def plain (L H y : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, test (level L k) y * (amp (level L k) H * y)
def correction (L H x y : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, test (level L k) x * (amp (level L k) H * y)
def shared (δ a b L H x y : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (debit δ a b * test (level L k) x -
    share δ a b * test (level L k) (x-y) + share δ b a * test (level L k) y) *
      (amp (level L k) H * y)

theorem shared_identity (δ a b L H x y : ℝ) (n : ℕ) :
    shared δ a b L H x y n = share δ a b * signal L H x y n +
      share δ b a * plain L H y n - b * correction L H x y n := by
  unfold shared signal response plain correction debit
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem plain_zero (L H y : ℝ) (n : ℕ) : plain L H y n = signal L H 0 y n := by
  unfold plain signal
  refine sum_congr rfl fun k _ => ?_
  rw [response,zero_sub,test,test,test,neg_sq]
  ring

theorem correction_upper (hL : 0 < L) (hH : 0 ≤ H) (hv : 0 < v) (n : ℕ) (x y : ℝ)
    (hx : ∑ k ∈ range n, test (level L k) x ^ 2 ≤ 4*v^2) :
    correction L H x y n ≤ 4*v * (y^2/(L+H) + 1) := by
  have hh (d : ℝ) :
      test d x * (amp d H * y) ≤ test d x ^ 2 / v + v * y^2 * amp d H ^ 2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hv]
    linarith only [sq_nonneg (test d x-v*amp d H*y),sq_nonneg (test d x+v*amp d H*y)]
  refine (sum_le_sum (s := range n) fun k _ => hh (level L k)).trans ?_
  rw [sum_add_distrib,← sum_div,← mul_sum]
  refine (add_le_add (div_le_div_of_nonneg_right hx hv.le)
    (mul_le_mul_of_nonneg_left (amp_sum hL hH n) (by positivity : 0 ≤ v*y^2))).trans_eq ?_
  field_simp
  ring

end Mott.Wind.Level
