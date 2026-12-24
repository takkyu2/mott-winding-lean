module

public import Winding.DetectTriple

/-! # Discarding impossible pair unions in the square cost -/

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

variable (R : Finset α → ι → ℝ)

theorem active_mean (hb : D.Built) (ρ : α → ℝ) :
    (fair ι).law.eval (fun c => triAll (D.run c) (activeTriple D R ρ)) =
      2 * (fair ι).law.eval (fun c => pairAll (D.run c) (activePair D R ρ)) := by
  let u := fun A B : Finset α => netCharge ρ A * flag (admitted D (A ∪ B))
  let v := fun A B : Finset α => netCharge ρ B * flag (admitted D (A ∪ B))
  have ht : activeTriple D R ρ = fun A B C =>
      thirdCost D (changeAt R) u A B C + thirdCost D (afterAdd R) v A B C := by
    funext A B C
    simp only [activeTriple,weightedTriples,u,v,thirdCost,add_mul,mul_assoc]
  have hp : activePair D R ρ = fun A B =>
      thirdRate D (changeAt R) u A B + thirdRate D (afterAdd R) v A B := by
    funext A B
    simp only [activePair,weightedPairs,u,v,thirdRate,add_mul,mul_assoc]
  simp_rw [ht,hp,triAll_add,pair_add]
  rw [Weighted.eval_add,third_isometry D _ _ hb,third_isometry D _ _ hb,Weighted.eval_add,mul_add]

theorem active_second (hb : D.Built) (hδ : 0 < δ) (hρ : Distribution ρ) :
    (fair ι).law.eval (secondTest D (spend δ ρ) R (fraction δ ρ)) ≤
      3 * (fair ι).law.eval (fun c => baseCost D R (D.run c)) +
      16 * slope δ * (fair ι).law.eval (fun c => pairAll (D.run c) (activePair D R ρ)) := by
  rw [score_square D _ R _ hb (spend_skew δ ρ),Weighted.eval_add]
  refine add_le_add (diagonal_bound D R hb hρ δ) ?_
  refine ((fair ι).law.eval_mono (fun c _ => active_total D R hδ hρ c)).trans_eq ?_
  rw [Weighted.eval_mul,active_mean D R hb]
  ring

end Mott.Wind.Detect
