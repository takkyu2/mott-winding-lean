module

public import Winding.DetectCost

/-! # Long-cycle test energy is small when the winding event is rare -/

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

def testExpense (ρ q : α → ℝ) (δ d : ℝ) (f : Perm α) :=
  ∑ A ∈ loops f, longTest ρ q δ d A ^ 2

theorem test_long (hρ : Distribution ρ) (hδ : 0 < δ) (hL : 0 < L)
    (v : ℝ) (n : ℕ) (ha : A ∈ loops f) :
    δ * ∑ k ∈ range n, longTest ρ q δ (level L k) A ^ 2 ≤
      (2 * flag (success ρ q δ v L f) + 4*v^2) * netCharge ρ A := by
  have hp : 0 ≤ 2 * flag (success ρ q δ v L f) + 4*v^2 :=
    add_nonneg (mul_nonneg (by norm_num) (flag_nonneg _)) (by positivity)
  by_cases hl : δ < netCharge ρ A
  swap
  · simpa only [longTest,ite_eq_right hl,zero_pow (by decide : 2 ≠ 0),sum_const_zero,mul_zero]
      using mul_nonneg hp (hρ.nonneg A)
  simp only [longTest,ite_eq_left hl]
  rw [mul_comm δ]
  refine mul_le_mul ?_ hl.le hδ.le hp
  by_cases hy : success ρ q δ v L f
  · rw [flag_one hy,mul_one]
    exact (test_sum hL n _).trans (le_add_of_nonneg_right (by positivity))
  have hx := le_of_not_gt (show ¬v^2*L < netCharge q A ^ 2 from
    fun h => hy ⟨A,ha,hl,h⟩)
  rw [flag_zero hy,mul_zero,zero_add]
  exact (test_small hL n _).trans ((div_le_iff₀ hL).mpr (by linarith only [hx]))

theorem test_setting (hρ : Distribution ρ) (hδ : 0 < δ) (hL : 0 < L)
    (v : ℝ) (n : ℕ) (f : Perm α) :
    δ * ∑ k ∈ range n, testExpense ρ q δ (level L k) f ≤
      2 * flag (success ρ q δ v L f) + 4*v^2 := by
  unfold testExpense
  rw [sum_comm,mul_sum]
  refine (sum_le_sum fun _ ha => test_long q hρ hδ hL v n ha).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right
    (add_nonneg (mul_nonneg (by norm_num) (flag_nonneg _)) (by positivity)) (hρ.sum_loops f)

def tests (ρ : α → ℝ) (δ L : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (fair ι).law.eval fun c => testExpense ρ q δ (level L k) (D.run c)

theorem tests_mean (hρ : Distribution ρ) (hδ : 0 < δ) (hL : 0 < L)
    (v : ℝ) (n : ℕ) :
    δ * tests D q ρ δ L n ≤ 2 * probability D q ρ δ v L + 4*v^2 := by
  rw [tests,← Weighted.eval_sum _ (range n) (fun k c => testExpense ρ q δ (level L k) (D.run c)),
    ← Weighted.eval_mul]
  refine (Weighted.eval_mono _ fun c _ => test_setting q hρ hδ hL v n (D.run c)).trans_eq ?_
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_const,(fair ι).total,mul_one]
  rfl

end Mott.Wind.Detect
