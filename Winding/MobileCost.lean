module

public import Winding.MobileCross

/-! # A uniform bound on the score square up to the exact change of active set -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
def overrun (ρ : α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (fair ι).law.eval (fun a =>
    triAll (D.run a) (remainder D q J ρ p δ (level L k) a))

def liability (ρ : α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (fair ι).law.eval (fun a => secondTest D (spend δ ρ)
    (scan D q J ρ p δ (level L k) a) (fraction δ ρ) a)

def buffer (δ t : ℝ) := 2 * (1/(3*δ)) + 1/4 + t/8

theorem liability_one (hb : D.Built) (hr : Rule D J) (hρ : Distribution ρ)
    (p : α) (hδ : 0 < δ) (d : ℝ) :
    (fair ι).law.eval (fun a => secondTest D (spend δ ρ) (scan D q J ρ p δ d a)
      (fraction δ ρ) a) ≤
    (fair ι).law.eval (fun a => diagonal D (spend δ ρ) (scan D q J ρ p δ d a)
      (fraction δ ρ) a) +
    16 * Probe.slope δ *
      (2 * (fair ι).law.eval (fun a => pairAll (D.run a) (pairBill D q J ρ p δ d a)) +
         (fair ι).law.eval (fun a => triAll (D.run a) (remainder D q J ρ p δ d a))) := by
  rw [score_square D _ _ _ hb (spend_skew _ _) (stable_scan D q J hr _ _ _ _),Weighted.eval_add]
  refine add_le_add le_rfl ((Weighted.eval_mono _ fun a _ =>
    mixed_sum D q J hr hρ p hδ d a).trans_eq ?_)
  rw [Weighted.eval_mul,Weighted.eval_add,tracked D q J hb]

theorem liability_bound (hb : D.Built) (hr : Rule D J) (hρ : Distribution ρ)
    (p : α) (hδ : 0 < δ) (hL : 0 < L) (n : ℕ)
    {t : ℝ} (ht : overrun D q J ρ p δ L n ≤ t) :
    liability D q J ρ p δ L n ≤
      costBound δ (buffer δ t) (2 * expense D q J ρ p δ L) := by
  have hp := pair_sum D q J hb hρ p hδ hL n
  refine (sum_le_sum (s := range n) fun k _ =>
    liability_one D q J hb hr hρ p hδ (level L k)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum]
  refine (add_le_add (diag_sum D q J hb hρ p hδ hL n)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num)) ht)
      (mul_nonneg (by norm_num) (zero_le_one.trans (slope_one hδ))))).trans_eq ?_
  unfold costBound buffer
  ring

end Mott.Wind.Mobile
