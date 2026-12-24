module

public import Winding.LevelSignal

/-! # Capturing the energy of a selected band at one of finitely many scales -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}

theorem fit_level (hL : 0 < L) (hR : L ≤ R) (hn : R ≤ level L n) :
    ∃ k ∈ range (n+1), R ≤ level L k ∧ level L k ≤ 2*R := by
  induction n with
  | zero => exact ⟨0,by simp,hn,by rw [first]; linarith⟩
  | succ k ih =>
    rcases le_total R (level L k) with h|h
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j,mem_range.mpr (by have := mem_range.mp hj; omega),hj'⟩
    exact ⟨k+1,by simp,hn,by rw [next]; linarith⟩

theorem bias_half (hd : 0 < d) (hu : 0 ≤ u) (he : u ≤ d) : 1/2 ≤ bias d u := by
  rw [bias,le_div_iff₀ (by positivity)]
  linarith

theorem bonus_level (hL : 0 < L) (hH : 0 ≤ H) (hR : L ≤ R) (hn : R ≤ level L n)
    (hx : x^2 ≤ L) (hy : (x-y)^2 ≤ R) :
    y^2 / (4*(2*R+H)) ≤ bonus L H x y (n+1) := by
  obtain ⟨k,hk,he,he'⟩ := fit_level hL hR hn
  have hd := level_pos hL k
  unfold bonus
  refine le_trans ?_ (single_le_sum (fun j _ => reward_nonneg (level_pos hL j) hH x y) hk)
  have h₁ := bias_half hd (sq_nonneg x) (hx.trans (hR.trans he))
  have h₂ := bias_half hd (sq_nonneg (x-y)) (hy.trans he)
  rw [show y^2 / (4*(2*R+H)) = y^2 / (2*R+H) * (1/2*(1/2)) by rw [div_eq_mul_inv, mul_inv_rev]; ring]
  exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (add_le_add_left he' _)) (mul_le_mul h₁ h₂ (by norm_num) (bias_nonneg hd (sq_nonneg _)))
    (by norm_num) (by positivity)

end Mott.Wind.Level
