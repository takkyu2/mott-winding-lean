module

public import Winding.LevelField

/-! # Finite-scale stability of the probe and its normalization -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}
open Probe
variable {ι : Type} [Fintype ι]


def delta (d : ℝ) (x y : ι → ℝ) :=
  norm2 (field d x - field d y) + (bias d (norm2 x) - bias d (norm2 y))^2

theorem field_close (hd : 0 < d) (x y : ι → ℝ) (he : d+norm2 y ≤ 4*(d+norm2 x)) :
    delta d x y ≤ 4 * amp d (norm2 y)^2 * norm2 (x-y) := by
  rw [delta,field_balance hd]
  refine mul_le_mul_of_nonneg_right ?_ (norm2_pos _)
  rw [sq,← mul_assoc]
  have h₁ := norm2_pos x
  have h₂ := norm2_pos y
  apply mul_le_mul_of_nonneg_right _ (by unfold amp; positivity)
  rw [amp,amp,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg d)]

theorem field_crude (d : ℝ) (x y : ι → ℝ) :
    norm2 (field d x - field d y) ≤ 2 * norm2 (field d x) + 2 * norm2 (field d y) := by
  simp only [norm2,Pi.sub_apply,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (field d x j + field d y j)]

theorem field_far (hL : 0 < L) (x y : ι → ℝ) (he : 4*(L+norm2 x) ≤ L+norm2 y) :
    L+norm2 y ≤ 4*norm2 (x-y) := by
  have hh : norm2 y ≤ 2*norm2 x + 2*norm2 (x-y) := by
    simp only [norm2,Pi.sub_apply,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    linarith only [sq_nonneg (2*x j-y j)]
  linarith

theorem fields_diff (hL : 0 < L) (x y : ι → ℝ) (n : ℕ) :
    ∑ k ∈ range n, norm2 (field (level L k) x - field (level L k) y) ≤
      (32 / (L + norm2 y)) * norm2 (x - y) := by
  have hp := norm2_pos y
  rcases le_total (4*(L+norm2 x)) (L+norm2 y) with h|h
  · refine (sum_le_sum (s := range n) fun k _ => field_crude (level L k) x y).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hh := field_far hL x y h
    have hk : 2*(∑ k ∈ range n, norm2 (field (level L k) x)) +
        2*(∑ k ∈ range n, norm2 (field (level L k) y)) ≤ 8 := by
      linarith only [fields_budget hL n x,fields_budget hL n y]
    linarith only [hh,mul_le_mul_of_nonneg_right hk (show 0 ≤ L + norm2 y by positivity)]
  have ht (k : ℕ) : norm2 (field (level L k) x - field (level L k) y) ≤
      4 * amp (level L k) (norm2 y)^2 * norm2 (x-y) :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (field_close (level_pos hL k) x y
      (by linarith only [level_lower hL k,h]))
  refine (sum_le_sum (s := range n) fun k _ => ht k).trans ?_
  rw [← sum_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (norm2_pos _)
  have he := amp_sum hL hp n
  rw [le_div_iff₀ (by positivity)] at he ⊢
  linarith only [he]

end Mott.Wind.Level
