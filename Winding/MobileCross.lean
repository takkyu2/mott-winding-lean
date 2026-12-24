module

public import Winding.MobileZero

/-! # Isolating the loss when the set of free switches changes -/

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
def remainder (ρ : α → ℝ) (p : α) (δ d : ℝ) (a : Toss ι) (A B C : Finset α) :=
  let E := circuit D (J (A ∪ B ∪ C)) a
  (between D (scan D q J ρ p δ d a) A B - between E (ray E q ρ p δ d) A B)^2 *
    flag (admitted E (A ∪ B ∪ C))

def joint (ρ : α → ℝ) (p : α) (δ d : ℝ) (a : Toss ι) (A B C : Finset α) :=
  tripleBill D q J ρ p δ d a A B C + remainder D q J ρ p δ d a A B C

theorem joint_zero (ρ : α → ℝ) (p : α) (δ d : ℝ)
    (hn : ¬ admitted (circuit D (J (A ∪ B ∪ C)) a) (A ∪ B ∪ C)) :
    joint D q J ρ p δ d a A B C = 0 := by
  simp only [joint,tripleBill,trio,activeTriple,remainder,flag_zero hn,mul_zero,add_zero]

theorem joint_bound (hρ : Distribution ρ) (p : α) (δ d : ℝ)
    (hm : admitted (circuit D (J (A ∪ B ∪ C)) a) (A ∪ B ∪ C)) :
    weightedTriples D (scan D q J ρ p δ d a) ρ A B C ≤ 2 * joint D q J ρ p δ d a A B C := by
  simp only [joint,tripleBill,trio,activeTriple,remainder,flag_one hm,mul_one,
    weightedTriples,thirdCost,changeAt,afterAdd,between,bridge_sub]
  unfold scan
  rw [fill_bridge D (J (A ∪ B ∪ C)) a]
  exact diff_price (hρ.nonneg _) (hρ.le _) (hρ.nonneg _) _ _ _

theorem mixed_bound (hr : Rule D J) (hρ : Distribution ρ) (p : α)
    (hδ : 0 < δ) (d : ℝ) (ht : Probe.Three (D.run a) A B C) :
    crossValue D (spend δ ρ) (scan D q J ρ p δ d a) (fraction δ ρ) A B C ≤
    8 * slope δ * (joint D q J ρ p δ d a A B C + joint D q J ρ p δ d a A C B) := by
  by_cases hm : admitted (circuit D (J (A ∪ B ∪ C)) a) (A ∪ B ∪ C)
  · have hx := hm
    rw [union_right_comm A B C] at hx
    refine (Probe.weighted_bound D _ hδ hρ ht).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (joint_bound D q J hρ p δ d hm) (joint_bound D q J hρ p δ d hx))
      (mul_nonneg (by norm_num) (zero_le_one.trans (slope_one hδ)))).trans_eq ?_
    ring
  have hx := hm
  rw [union_right_comm A B C] at hx
  rw [cross_zero D q J hr ρ p δ d ht hm,joint_zero D q J ρ p δ d hm,
    joint_zero D q J ρ p δ d hx,add_zero,mul_zero]

theorem mixed_sum (hr : Rule D J) (hρ : Distribution ρ) (p : α)
    (hδ : 0 < δ) (d : ℝ) (a : Toss ι) :
    triAll (D.run a) (crossValue D (spend δ ρ) (scan D q J ρ p δ d a) (fraction δ ρ)) ≤
      16 * slope δ * (triAll (D.run a) (tripleBill D q J ρ p δ d a) +
        triAll (D.run a) (remainder D q J ρ p δ d a)) := by
  refine (triAll_mono (G := fun A B C => 8 * slope δ *
    (joint D q J ρ p δ d a A B C + joint D q J ρ p δ d a A C B))
      (fun _ _ _ ht => mixed_bound D q J hr hρ p hδ d ht)).trans_eq ?_
  rw [triAll_mul,triAll_add,triAll_swap _ (joint D q J ρ p δ d a)]
  unfold joint
  rw [triAll_add]
  ring

end Mott.Wind.Mobile
