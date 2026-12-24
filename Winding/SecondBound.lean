module

public import Winding.WeightedCross

/-! # Mean-square estimate for a test supported only on long cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}

theorem cost_bound (hb : D.Built) (hρ : Distribution ρ)
    (a : Toss ι) (ha : A ∈ loops (D.run a)) :
    sameCost D (spend δ ρ) (R A) A a ≤ halfNorm D (R A) A := by
  refine sum_le_sum fun j hj => ?_
  have hd := loops_disjoint (cut_apart D hb ha hj)
  rw [cut_incr D _ hb (spend_skew δ ρ) ha hj,mul_pow]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (debit_le _ (hρ.nonneg _) (hρ.nonneg _) (hρ.pair hd))

theorem outside_bound (hρ : Distribution ρ) (δ : ℝ) (f : Perm α) :
    pairAll f (fun A B => outValue D R (fraction δ ρ) A B ^ 2) ≤
    pairAll f (fun A B => between D R A B ^ 2) := by
  refine sum_le_sum fun A ha => sum_le_sum fun B hb => ?_
  have hd := distinct_loops ha (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
  dsimp only
  rw [outValue,fraction,mul_pow]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (share_abs _ (hρ.nonneg _) (hρ.nonneg _) (hρ.pair hd))

def baseCost (f : Perm α) :=
  ∑ A ∈ loops f, halfNorm D (R A) A

theorem diagonal_bound (hb : D.Built) (hρ : Distribution ρ) (δ : ℝ) :
    (fair ι).law.eval (diagonal D (spend δ ρ) R (fraction δ ρ)) ≤
    3 * (fair ι).law.eval (fun a => baseCost D R (D.run a)) := by
  have he (a : Toss ι) (_ : a ∈ (fair ι).law.dom) :
      diagonal D (spend δ ρ) R (fraction δ ρ) a ≤
      pairAll (D.run a) (fun A B => between D R A B ^ 2) + baseCost D R (D.run a) :=
    add_le_add (outside_bound D R hρ δ _) (sum_le_sum fun _ ha => cost_bound D R hb hρ _ ha)
  refine ((fair ι).law.eval_mono he).trans_eq ?_
  rw [Weighted.eval_add,sum_isometry D R hb]
  unfold baseCost
  ring

theorem second_bound (hb : D.Built) (hδ : 0 < δ) (hρ : Distribution ρ) :
    (fair ι).law.eval (secondTest D (spend δ ρ) R (fraction δ ρ)) ≤
      3 * (fair ι).law.eval (fun a => baseCost D R (D.run a)) +
      16 * slope δ * (fair ι).law.eval (fun a => pairAll (D.run a) (weightedPairs D R ρ)) := by
  rw [score_square D _ R _ hb (spend_skew δ ρ),Weighted.eval_add]
  refine add_le_add (diagonal_bound D R hb hρ δ) ?_
  refine ((fair ι).law.eval_mono (fun a _ => triple_total D R hδ hρ (D.run a))).trans_eq ?_
  rw [Weighted.eval_mul,weighted_mean D R hb]
  ring

end Mott.Wind.Probe
