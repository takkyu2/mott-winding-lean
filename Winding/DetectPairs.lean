module

public import Winding.DetectBeam

/-! # The total pair correction at every setting of the circuit -/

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

def oscill (χ : Finset α → ℝ) (A B : Finset α) :=
  (χ A - χ (A ∪ B)) ^ 2 * flag (admitted D (A ∪ B))

def changes (χ : Finset α → ℝ) (p : α) (L : ℝ) (n : ℕ) (T B : Finset α) :=
  χ T ^ 2 * variationAt D q p L n (T \ B) T

theorem changes_pos (χ : Finset α → ℝ) (p : α) (L : ℝ) (n : ℕ) (T B : Finset α) :
    0 ≤ changes D q χ p L n T B :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => norm2_pos _)

def paidPair (ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (L : ℝ) (n : ℕ) (A B : Finset α) :=
  ∑ k ∈ range n, activePair D (beam D q χ p (level L k)) ρ A B

theorem both_bound (hs : Screen D p ρ δ χ) (hρ : Distribution ρ)
    (ha : p ∈ A) (hd : Disjoint A B) (hL : 0 < L) (n : ℕ) :
    paidPair D q ρ χ p L n A B + paidPair D q ρ χ p L n B A ≤
      8 * oscill D χ A B + 4 * changes D q χ p L n (A ∪ B) B + 2 * netCharge ρ B := by
  unfold paidPair activePair oscill
  simp only [union_comm B A]
  by_cases he : admitted D (A ∪ B)
  swap
  · simp only [flag_zero he,mul_zero,sum_const_zero,zero_add]
    exact add_nonneg (mul_nonneg (by norm_num) (changes_pos D q χ p L n _ _))
      (mul_nonneg (by norm_num) (hρ.nonneg _))
  simp only [flag_one he,mul_one,← sum_add_distrib]
  have hz (k : ℕ) := beam_zero D q (p := p) (level L k) (hs.absent (disjoint_left.mp hd ha))
  refine (sum_le_sum (s := range n) fun k _ =>
    two_terms D hρ _ hd (hz k) (beam_off D q χ p _ hd)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,changes]
  have hu : (A ∪ B) \ B = A := by rw [union_comm,sdiff_ab hd.symm]
  rw [hu]
  linarith only [beam_diff D q χ p hL n A (A ∪ B),
    mul_le_mul_of_nonneg_left (beam_budget D q hs hL n (A ∪ B)) (hρ.nonneg B)]

theorem pair_price (hs : Screen D p ρ δ χ) (hρ : Distribution ρ)
    (hL : 0 < L) (n : ℕ) (f : Perm α) :
    ∑ k ∈ range n, pairAll f (activePair D (beam D q χ p (level L k)) ρ) ≤
      8 * sides f p (oscill D χ) +
      4 * sides f p (fun A B => changes D q χ p L n (A ∪ B) B) + 2 := by
  have hz : ∀ A B, p ∉ A → p ∉ B → paidPair D q ρ χ p L n A B = 0 := by
    intro A B ha hb
    exact sum_eq_zero fun _ _ => active_zero D q hs _ ha hb
  rw [← pair_sum_comm f (range n) (fun k => activePair D (beam D q χ p (level L k)) ρ)]
  change pairAll f (paidPair D q ρ χ p L n) ≤ _
  rw [rooted_pairs f p (paidPair D q ρ χ p L n) hz]
  unfold sides
  refine le_trans (sum_le_sum fun B hB =>
    both_bound D q hs hρ (own _ _) (disjoint_of_other hB).symm hL n) ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) (mass_others hρ f p))

end Mott.Wind.Detect
