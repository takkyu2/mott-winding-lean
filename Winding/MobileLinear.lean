module

public import Winding.MobileCost

/-! # A linear inequality including the exact price of changing active switches -/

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
theorem trial (ρ : α → ℝ) (p : α) (δ d v : ℝ) :
    2*v * (fair ι).law.eval (fun a => testing D (spend δ ρ) (scan D q J ρ p δ d a)
      (fraction δ ρ) (longTest ρ q δ d) a) ≤
    v^2 * (fair ι).law.eval (fun a => secondTest D (spend δ ρ) (scan D q J ρ p δ d a)
      (fraction δ ρ) a) + (fair ι).law.eval (fun a => testExpense ρ q δ d (D.run a)) := by
  have he := (fair ι).law.eval_mono fun c _ =>
    trial_squares D q ρ δ d v (scan D q J ρ p δ d c) c
  rwa [Weighted.eval_mul,Weighted.eval_add,Weighted.eval_mul] at he

theorem reply_upper (hb : D.Built) (hr : Rule D J) (hρ : Distribution ρ)
    (p : α) (hδ : 0 < δ) (hL : 0 < L) (v : ℝ) (n : ℕ)
    {t : ℝ} (ht : overrun D q J ρ p δ L n ≤ t) :
    δ * (2*v * reply D q J ρ p δ L n) ≤
      δ * (v^2 * costBound δ (buffer δ t) (2 * expense D q J ρ p δ L)) +
      2 * Detect.probability D q ρ δ v L + 4*v^2 := by
  have hh : 2*v * reply D q J ρ p δ L n ≤
      v^2 * liability D q J ρ p δ L n + tests D q ρ δ L n := by
    rw [reply,liability,tests,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun k _ => trial D q J ρ p δ (level L k) v
  refine (mul_le_mul_of_nonneg_left hh hδ.le).trans ?_
  rw [mul_add,add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (liability_bound D q J hb hr hρ p hδ hL n ht) (sq_nonneg _)) hδ.le)
    (tests_mean D q hρ hδ hL v n)

theorem linear (hb : D.Built) (hr : Rule D J) (hρ : Distribution ρ) (p : α)
    (hL : 0 < L) (ha : 0 < z) (hK : 0 < K) (hw : 0 < w)
    (hδ : 0 < δ) (hv : 0 < v) (hv' : v ≤ 1)
    {t : ℝ} (ht : ∀ n, overrun D q J ρ p δ L n ≤ t) :
    premium δ z K w v * (prospect D q J ρ p δ z w L - (1+z)/K * (2 * expense D q J ρ p δ L)) ≤
      v^2 * Detect.overhead δ (buffer δ t) (2 * expense D q J ρ p δ L) +
        Detect.charge δ z K w v * Detect.probability D q ρ δ v L := by
  obtain ⟨n,hn⟩ := (harvest_lower D q J hb hr p hL ha hK hw hρ hδ hv hv').exists
  have hu := reply_upper D q J hb hr hρ p hδ hL v (n+1) (ht _)
  have hs := le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn (by positivity)) hδ.le) hu
  refine le_trans ?_ (linearise hv hs)
  refine mul_le_mul_of_nonneg_left ?_ (premium_pos hδ ha hK hw hv).le
  linarith only [prospect_le D q J ρ p hδ hL ha hK w,
    mul_nonneg (by positivity : 0 ≤ (1+z)/K) (expense_nonneg D q J ρ p δ hL)]

end Mott.Wind.Mobile
