module

public import Winding.SectionMass

/-! # The triple remainder is controlled by two weighted squared norms -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}

def changeAt (A C₀ : Finset α) := R A - R (A ∪ C₀)
def afterAdd (A C₀ : Finset α) := R (A ∪ C₀)

def weightedTriples (ρ : α → ℝ) (A B C₀ : Finset α) :=
  thirdCost D (changeAt R) (fun U _ => netCharge ρ U) A B C₀ +
  thirdCost D (afterAdd R) (fun _ V => netCharge ρ V) A B C₀

def weightedPairs (ρ : α → ℝ) (A C₀ : Finset α) :=
  thirdRate D (changeAt R) (fun U _ => netCharge ρ U) A C₀ +
  thirdRate D (afterAdd R) (fun _ V => netCharge ρ V) A C₀

omit [Fintype α] in
theorem bridge_sub (h g : ι → ℝ) (A B : Finset α) :
    bridge D (h - g) A B = bridge D h A B - bridge D g A B := by
  simp only [bridge,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem cross_scalar (δ : ℝ) (ρ : α → ℝ) (hd : Three f A B C₀) :
    crossValue D (spend δ ρ) R (fraction δ ρ) A B C₀ =
    compound δ (netCharge ρ A) (netCharge ρ B) (netCharge ρ C₀)
      (between D R A B) (between D R A C₀)
      (bridge D (R (A ∪ B ∪ C₀)) A B) (bridge D (R (A ∪ B ∪ C₀)) A C₀) := by
  unfold crossValue outCross outValue inOut twoJoins compound coeff0 coeff1 coeff2 spend fraction
  rw [net_union ρ hd.left,net_union ρ hd.right,union_right_comm A C₀ B]
  ring

theorem weighted_bound (hδ : 0 < δ) (hρ : Distribution ρ) (hd : Three f A B C₀) :
    crossValue D (spend δ ρ) R (fraction δ ρ) A B C₀ ≤
      4 * slope δ * (weightedTriples D R ρ A B C₀ + weightedTriples D R ρ A C₀ B) := by
  rw [cross_scalar D R δ ρ hd]
  refine (compound_le hδ (hρ.nonneg _) (hρ.nonneg _) (hρ.nonneg _) (hρ.three hd)
    _ _ _ _).trans_eq ?_
  unfold weightedTriples thirdCost changeAt afterAdd between
  dsimp only
  rw [bridge_sub,bridge_sub,net_union ρ hd.left,net_union ρ hd.right,union_right_comm A C₀ B]
  ring

theorem triple_total (hδ : 0 < δ) (hρ : Distribution ρ) (f : Perm α) :
    triAll f (crossValue D (spend δ ρ) R (fraction δ ρ)) ≤
      8 * slope δ * triAll f (weightedTriples D R ρ) := by
  refine (triAll_mono (G := fun A B C₀ =>
    4 * slope δ * (weightedTriples D R ρ A B C₀ + weightedTriples D R ρ A C₀ B))
    (fun _ _ _ hd => weighted_bound D R hδ hρ hd)).trans_eq ?_
  rw [triAll_mul,triAll_add,triAll_swap f (weightedTriples D R ρ)]
  ring

theorem weighted_mean (hb : D.Built) (ρ : α → ℝ) :
    (fair ι).law.eval (fun a => triAll (D.run a) (weightedTriples D R ρ)) =
      2 * (fair ι).law.eval (fun a => pairAll (D.run a) (weightedPairs D R ρ)) := by
  unfold weightedTriples weightedPairs
  simp_rw [triAll_add,pair_add]
  rw [Weighted.eval_add,third_isometry D _ _ hb,third_isometry D _ _ hb,Weighted.eval_add,mul_add]

end Mott.Wind.Probe
