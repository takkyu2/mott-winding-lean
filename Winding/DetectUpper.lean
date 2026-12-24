module

public import Winding.DetectTests

/-! # A uniform second-moment inequality for the bounded winding tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}
variable {χ : Finset α → ℝ} {J M P : ℝ}

theorem trial_squares (ρ : α → ℝ) (δ d z : ℝ) (R : Finset α → ι → ℝ)
    (c : Toss ι) :
    2*z * testing D (spend δ ρ) R (fraction δ ρ) (longTest ρ q δ d) c ≤
      z^2 * secondTest D (spend δ ρ) R (fraction δ ρ) c +
      testExpense ρ q δ d (D.run c) := by
  rw [testing,secondTest,testExpense,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  linarith only [sq_nonneg (z * score D (spend δ ρ) R (fraction δ ρ) c A -
    longTest ρ q δ d A)]

theorem trial_mean (ρ : α → ℝ) (δ d z : ℝ) (R : Finset α → ι → ℝ) :
    2*z * (fair ι).law.eval (testing D (spend δ ρ) R (fraction δ ρ) (longTest ρ q δ d)) ≤
      z^2 * (fair ι).law.eval (secondTest D (spend δ ρ) R (fraction δ ρ)) +
      (fair ι).law.eval (fun c => testExpense ρ q δ d (D.run c)) := by
  have he := (fair ι).law.eval_mono fun c _ => trial_squares D q ρ δ d z R c
  rwa [Weighted.eval_mul,Weighted.eval_add,Weighted.eval_mul] at he

theorem response_upper (hb : D.Built) (hs : Screen D p ρ δ χ) (hρ : Distribution ρ)
    (hδ : 0 < δ) (hL : 0 < L) (z v : ℝ) (n : ℕ) :
    δ * (2*z * response D q ρ χ p δ L n) ≤
      δ * (z^2 * costBound δ (motion D χ p) (spread D q χ p L)) +
      2 * probability D q ρ δ v L + 4*v^2 := by
  have hh : 2*z * response D q ρ χ p δ L n ≤
      z^2 * testCost D q ρ χ p δ L n + tests D q ρ δ L n := by
    rw [response,testCost,tests,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun k _ => trial_mean D q ρ δ (level L k) z _
  refine (mul_le_mul_of_nonneg_left hh hδ.le).trans ?_
  rw [mul_add,add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cost_bound D q hb hs hρ hδ hL n) (sq_nonneg _)) hδ.le)
    (tests_mean D q hρ hδ hL v n)

theorem squeeze (hb : D.Built) (hs : Screen D p ρ δ χ)
    (hL : 0 < L) (ha : 0 < a) (hK : 0 < K) (hw : 0 < w)
    (hρ : Distribution ρ) (hδ : 0 < δ) (hv : 0 < v) (hv' : v ≤ 1) :
    δ * (2*v * (returnRate a K w * yieldAt D q ρ χ p a K w L - 14*v -
      fine a K w v * probability D q ρ δ v L)) ≤
      δ * (v^2 * costBound δ (motion D χ p) (spread D q χ p L)) +
      2 * probability D q ρ δ v L + 4*v^2 := by
  obtain ⟨n,hn⟩ := (gain_mean D q hb hs hL ha hK hw hρ hδ hv hv').exists
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn (by positivity)) hδ.le)
    (response_upper D q hb hs hρ hδ hL v v (n+1))

end Mott.Wind.Detect
