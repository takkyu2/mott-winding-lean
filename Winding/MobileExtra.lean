module

public import Winding.MobileToll

/-! # Summing the cost of frozen gates over exterior cycles -/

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
  {M S V : Finset ι} {U : Finset α} {d : ℝ}
theorem pull_outer (H : Toss ι → Bifun α) :
    (fair ι).law.eval (fun a => ∑ U, ∑ C ∈ outside (D.run a) U, H a U C) =
    ∑ U, ∑ C, (fair ι).law.eval (fun a => H a U C * flag (C ∈ outside (D.run a) U)) := by
  rw [Weighted.eval_sum _ univ (fun U a => ∑ C ∈ outside (D.run a) U, H a U C)]
  refine sum_congr rfl fun U _ => ?_
  rw [← Weighted.eval_sum _ univ (fun C a => H a U C * flag (C ∈ outside (D.run a) U))]
  exact Weighted.eval_congr _ fun a _ => by
    simp [flag,mul_ite]

theorem pull_single (p : α) (H : Toss ι → Bifun α) :
    ∑ U, ∑ C, (fair ι).law.eval (fun a => Freeze.single D U p a *
      (H a U C * flag (C ∈ outside (D.run a) U))) =
      (fair ι).law.eval (fun a => sides (D.run a) p (H a)) := by
  simp only [← mul_assoc]
  rw [← pull_outer D (fun a U C => Freeze.single D U p a * H a U C)]
  refine Weighted.eval_congr _ fun a _ => ?_
  simp only [← mul_sum]
  simp only [Freeze.single,flag,ite_mul,zero_mul,one_mul,sum_ite_eq,
    mem_univ,ite_true,outer_disjoint (listed _ _)]
  rfl

def extra (ρ : α → ℝ) (p : α) (δ L : ℝ) :=
  (fair ι).law.eval (fun a => sides (D.run a) p (toll D q J ρ p δ L a))

theorem overrun_le (hb : D.Built) (hr : Rule D J) (ρ : α → ℝ) (p : α)
    (hδ : 0 < δ) (hL : 0 < L) (n : ℕ) :
    overrun D q J ρ p δ L n ≤ 2 * extra D q J ρ p δ L := by
  rw [overrun,← Weighted.eval_sum _ (range n) (fun k a =>
    triAll (D.run a) (remainder D q J ρ p δ (level L k) a))]
  simp_rw [remainder_expand D q J hb hr ρ p hδ L n]
  rw [Weighted.eval_mul,pull_outer,extra,← pull_single]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun U _ => sum_le_sum fun C _ => step_toll D q J hb hr ρ p δ hL n U C)
    (by norm_num)

end Mott.Wind.Mobile
