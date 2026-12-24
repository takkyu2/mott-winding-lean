module

public import Winding.DetectSpread

/-! # A square cost uniform in the number of dyadic test scales -/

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

def costBound (δ J M : ℝ) := 6 + 16 * slope δ * (8*J + 256*M + 2)

def testCost (ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (fair ι).law.eval
    (secondTest D (spend δ ρ) (beam D q χ p (level L k)) (fraction δ ρ))

theorem base_cap (hs : Screen D p ρ δ χ) (hL : 0 < L) (n : ℕ) :
    ∑ k ∈ range n, (fair ι).law.eval
      (fun c => baseCost D (beam D q χ p (level L k)) (D.run c)) ≤ 2 := by
  rw [← Weighted.eval_sum _ (range n)
    (fun k c => baseCost D (beam D q χ p (level L k)) (D.run c))]
  exact Weighted.eval_upper _ (fair ι).total (fun _ _ => beam_base D q hs hL n _)

theorem pair_cap (hb : D.Built) (hs : Screen D p ρ δ χ) (hρ : Distribution ρ)
    (hL : 0 < L) (n : ℕ) :
    ∑ k ∈ range n, (fair ι).law.eval
      (fun c => pairAll (D.run c) (activePair D (beam D q χ p (level L k)) ρ)) ≤
    8 * motion D χ p + 256 * spread D q χ p L + 2 := by
  rw [← Weighted.eval_sum _ (range n)
    (fun k c => pairAll (D.run c) (activePair D (beam D q χ p (level L k)) ρ))]
  refine le_trans (Weighted.eval_mono _ fun c _ => pair_price D q hs hρ hL n (D.run c)) ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,
    Weighted.eval_const,(fair ι).total,mul_one,motion]
  linarith only [spread_bound D q hb hs hL n]

theorem cost_bound (hb : D.Built) (hs : Screen D p ρ δ χ) (hρ : Distribution ρ)
    (hδ : 0 < δ) (hL : 0 < L) (n : ℕ) :
    testCost D q ρ χ p δ L n ≤ costBound δ (motion D χ p) (spread D q χ p L) := by
  refine le_trans (sum_le_sum (s := range n) fun k _ =>
    active_second D (beam D q χ p (level L k)) hb hδ hρ) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,costBound]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pair_cap D q hb hs hρ hL n)
    (mul_nonneg (by norm_num) (zero_le_one.trans (slope_one hδ))))
  linarith only [base_cap D q hs hL n]

end Mott.Wind.Detect
