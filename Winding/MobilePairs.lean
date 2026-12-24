module

public import Winding.MobileTrack

/-! # Mass changes and fields within a common parent circuit -/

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
def across (ρ : α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) (a : Toss ι) : Bifun α :=
  fun A B => ∑ k ∈ range n, pairBill D q J ρ p δ (level L k) a A B

omit [Fintype ι] in
theorem across_le (hρ : Distribution ρ) (p : α) (hδ : 0 < δ) (hL : 0 < L)
    (n : ℕ) (a : Toss ι) (B : Finset α) (hd : Disjoint (loop (D.run a) p) B) :
    let A := loop (D.run a) p
    across D q J ρ p δ L n a A B + across D q J ρ p δ L n a B A ≤
      8 * |withMass δ ρ A - withMass δ ρ (A ∪ B)| +
      4 * movement D q J ρ p δ L n a A B + 2 * netCharge ρ B := by
  let A := loop (D.run a) p
  let S := J (A ∪ B)
  let E := circuit D S a
  dsimp only [across,pairBill,duo]
  rw [union_comm B (loop (D.run a) p)]
  refine le_trans (both_bound E q (selection E ρ p hδ) hρ (own _ _) hd hL n) ?_
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl) le_rfl
  have hx := selected_cost E ρ δ p (Freeze.slice S a) B
  rw [show E.run (Freeze.slice S a) = D.run a from congrArg D.run (pad_slice S a)] at hx
  exact hx

omit [Fintype ι] in
theorem across_sum (hρ : Distribution ρ) (p : α) (hδ : 0 < δ) (hL : 0 < L)
    (n : ℕ) (a : Toss ι) :
    ∑ k ∈ range n, pairAll (D.run a) (pairBill D q J ρ p δ (level L k) a) ≤
      8 * (1/(3*δ)) + 4 * sides (D.run a) p (movement D q J ρ p δ L n a) + 2 := by
  have hz : ∀ A B, p ∉ A → p ∉ B → across D q J ρ p δ L n a A B = 0 := by
    intro A B ha hb
    exact sum_eq_zero fun k _ => active_zero (circuit D (J (A ∪ B)) a) q
      (selection _ ρ p hδ) _ ha hb
  rw [← pair_sum_comm (D.run a) (range n) (fun k => pairBill D q J ρ p δ (level L k) a)]
  change pairAll (D.run a) (across D q J ρ p δ L n a) ≤ _
  rw [rooted_pairs _ p _ hz]
  unfold sides
  refine (sum_le_sum fun B hB =>
    across_le D q J hρ p hδ hL n a B (disjoint_of_other hB).symm).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mass_fluctuates hδ hρ _ _ (listed _ _)) (by norm_num)) le_rfl)
    (mul_le_of_le_one_right (by norm_num) (mass_others hρ _ p))

theorem pair_sum (hb : D.Built) (hρ : Distribution ρ) (p : α)
    (hδ : 0 < δ) (hL : 0 < L) (n : ℕ) :
    ∑ k ∈ range n, (fair ι).law.eval (fun a =>
      pairAll (D.run a) (pairBill D q J ρ p δ (level L k) a)) ≤
      8 * (1/(3*δ)) + 256 * expense D q J ρ p δ L + 2 := by
  rw [← Weighted.eval_sum _ (range n)
    (fun k a => pairAll (D.run a) (pairBill D q J ρ p δ (level L k) a))]
  refine le_trans (Weighted.eval_mono _ fun a _ => across_sum D q J hρ p hδ hL n a) ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_const,Weighted.eval_mul,
    Weighted.eval_const,(fair ι).total,mul_one,mul_one]
  linarith only [movement_le D q J hb ρ p hδ hL n]

end Mott.Wind.Mobile
