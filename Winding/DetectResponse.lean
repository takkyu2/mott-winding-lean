module

public import Winding.DetectField

/-! # From the bounded tests to the sum of the parent responses -/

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

def response (ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (fair ι).law.eval (testing D (spend δ ρ) (beam D q χ p (level L k))
    (fraction δ ρ) (longTest ρ q δ (level L k)))

theorem reading_eval (hb : D.Built) (hs : Screen D p ρ δ χ) (d : ℝ) :
    (fair ι).law.eval (testing D (spend δ ρ) (beam D q χ p d)
      (fraction δ ρ) (longTest ρ q δ d)) =
    (fair ι).law.eval (fun c => sides (D.run c) p (reading D q ρ χ p δ d)) := by
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [integration_parts D _ _ _ _ hb (spend_skew _ _),← Weighted.eval_mul]
  exact Weighted.eval_congr _ fun a _ =>
    pairs_symmetric (D.run a) p (reading D q ρ χ p δ d)
      (fun _ _ => reading_zero D q hs d) (reading_swap D q ρ χ p δ d)

theorem reading_split (hb : D.Built) (hs : Screen D p ρ δ χ)
    (ha : p ∈ A) (hB : B ∈ loops (D.run c)) (hd : Disjoint A B) (L : ℝ) (n : ℕ) :
    ∑ k ∈ range n, reading D q ρ χ p δ (level L k) A B =
      χ (A ∪ B) * Level.splitTest ρ q δ L (powerAt D q p (A ∪ B)) n (A ∪ B) B := by
  have he : (A ∪ B) \ B = A := by rw [union_comm,sdiff_ab hd.symm]
  rw [Level.splitTest,mul_sum,he]
  refine sum_congr rfl fun k _ => ?_
  rw [reading,beam_between D q hb hs ha hB hd]
  ring

theorem response_eq (hb : D.Built) (hs : Screen D p ρ δ χ) (L : ℝ) (n : ℕ) :
    response D q ρ χ p δ L n = ∑ T, χ T *
      twins D T p (Level.splitTest ρ q δ L (powerAt D q p T) n T) := by
  unfold response
  simp_rw [reading_eval D q hb hs,← twins_mul]
  rw [← Weighted.eval_sum _ (range n)
        (fun k c => sides (D.run c) p (reading D q ρ χ p δ (level L k))),
    mean_two D p (fun T B => χ T * Level.splitTest ρ q δ L (powerAt D q p T) n T B)]
  refine Weighted.eval_congr _ fun c _ => ?_
  unfold sides
  rw [sum_comm]
  exact sum_congr rfl fun B hB => reading_split D q hb hs (own _ _)
    (mem_erase.mp hB).2 (disjoint_of_other hB).symm _ _

end Mott.Wind.Detect
