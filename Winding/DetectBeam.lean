module

public import Winding.DetectSides

/-! # Cost of a smooth selection of parents at all scales -/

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

theorem beam_budget (hs : Screen D p ρ δ χ) (hL : 0 < L) (n : ℕ) (T : Finset α) :
    ∑ k ∈ range n, norm2 (beam D q χ p (level L k) T) ≤ 2 := by
  refine le_trans (sum_le_sum fun k _ => ?_) (fields_budget hL n (voltageGap D q p T))
  refine sum_le_sum fun j _ => ?_
  rw [beam,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hs.low _) (hs.high _))

theorem beam_base (hs : Screen D p ρ δ χ) (hL : 0 < L) (n : ℕ) (f : Perm α) :
    ∑ k ∈ range n, baseCost D (beam D q χ p (level L k)) f ≤ 2 := by
  refine le_trans (sum_le_sum fun k _ => ?_) (beam_budget D q hs hL n (loop f p))
  rw [baseCost,root_sum f p]
  · apply half_le
  intro A ha
  rw [beam_zero D q _ (hs.absent ha),half_zero]

theorem beam_change (χ : Finset α → ℝ) (p : α) (d : ℝ) (A T : Finset α) :
    norm2 (beam D q χ p d A - beam D q χ p d T) ≤
      2 * (χ A - χ T)^2 * norm2 (Level.field d (voltageGap D q p A)) +
      2 * χ T ^ 2 * norm2 (Level.field d (voltageGap D q p A) -
        Level.field d (voltageGap D q p T)) := by
  simp only [norm2,mul_sum,← sum_add_distrib,Pi.sub_apply,beam]
  refine sum_le_sum fun j _ => ?_
  let u := Level.field d (voltageGap D q p A) j
  let v := Level.field d (voltageGap D q p T) j
  linarith only [sq_nonneg ((χ A - χ T)*u - χ T*(u-v))]

def variationAt (p : α) (L : ℝ) (n : ℕ) (A T : Finset α) :=
  ∑ k ∈ range n, norm2 (Level.field (level L k) (voltageGap D q p A) -
    Level.field (level L k) (voltageGap D q p T))

theorem beam_diff (χ : Finset α → ℝ) (p : α) (hL : 0 < L) (n : ℕ) (A T : Finset α) :
    ∑ k ∈ range n, norm2 (beam D q χ p (level L k) A - beam D q χ p (level L k) T) ≤
    4 * (χ A - χ T)^2 + 2 * χ T ^ 2 * variationAt D q p L n A T := by
  refine (sum_le_sum (s := range n) fun k _ => beam_change D q χ p (level L k) A T).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold variationAt
  linarith only [mul_le_mul_of_nonneg_left (fields_budget hL n (voltageGap D q p A))
    (by positivity : 0 ≤ 2 * (χ A - χ T)^2)]

end Mott.Wind.Detect
