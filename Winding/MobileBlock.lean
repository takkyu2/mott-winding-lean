module

public import Winding.MobileDiagonal

/-! # Restricting the three-to-two cycle isometry to a specified union -/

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
def blockThree (T : Finset α) (F : Trifun α) : Trifun α :=
  fun A B C => F A B C * flag (A ∪ B ∪ C = T)

def blockTwo (T : Finset α) (F : Bifun α) : Bifun α :=
  fun A B => F A B * flag (A ∪ B = T)

theorem three_index (f : Perm α) (F : Finset α → Trifun α) :
    ∑ T, triAll f (blockThree T (F T)) =
      triAll f (fun A B C => F (A ∪ B ∪ C) A B C) := by
  unfold triAll
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun C _ => by simp [blockThree,flag,mul_ite]

theorem two_index (f : Perm α) (F : Finset α → Bifun α) :
    ∑ T, pairAll f (blockTwo T (F T)) =
      pairAll f (fun A B => F (A ∪ B) A B) := by
  rw [← pair_sum_comm f univ (fun T => blockTwo T (F T))]
  congr 1
  funext A B
  simp [blockTwo,flag,mul_ite]

theorem track_three (F : Finset α → Toss ι → Trifun α)
    (he : ∀ T a b, Apart (J T) a b → F T a = F T b) :
    total (fun T a => (fair (J T)).law.eval fun c =>
      triAll ((circuit D (J T) a).run c) (blockThree T (F T a))) =
      (fair ι).law.eval (fun a => triAll (D.run a)
        (fun A B C => F (A ∪ B ∪ C) a A B C)) := by
  refine Eq.trans ?_ ((on_pads J (fun T a => triAll (D.run a) (blockThree T (F T a)))).trans
    (Weighted.eval_congr _ fun a _ => three_index _ (fun T => F T a)))
  exact total_congr fun T a => Weighted.eval_congr _ fun c _ =>
    by rw [← he T _ _ (pad_apart _ a c)]; rfl

theorem track_two (F : Finset α → Toss ι → Bifun α)
    (he : ∀ T a b, Apart (J T) a b → F T a = F T b) :
    total (fun T a => (fair (J T)).law.eval fun c =>
      pairAll ((circuit D (J T) a).run c) (blockTwo T (F T a))) =
      (fair ι).law.eval (fun a => pairAll (D.run a)
        (fun A B => F (A ∪ B) a A B)) := by
  refine Eq.trans ?_ ((on_pads J (fun T a => pairAll (D.run a) (blockTwo T (F T a)))).trans
    (Weighted.eval_congr _ fun a _ => two_index _ (fun T => F T a)))
  exact total_congr fun T a => Weighted.eval_congr _ fun c _ =>
    by rw [← he T _ _ (pad_apart _ a c)]; rfl

theorem active_block (R : Finset α → ι → ℝ) (hb : D.Built) (ρ : α → ℝ) (T : Finset α) :
    (fair ι).law.eval (fun c => triAll (D.run c) (blockThree T (activeTriple D R ρ))) =
      2 * (fair ι).law.eval (fun c => pairAll (D.run c) (blockTwo T (activePair D R ρ))) := by
  let u := fun A B : Finset α => netCharge ρ A * (flag (admitted D (A ∪ B)) * flag (A ∪ B = T))
  let v := fun A B : Finset α => netCharge ρ B * (flag (admitted D (A ∪ B)) * flag (A ∪ B = T))
  have ht : blockThree T (activeTriple D R ρ) = fun A B C =>
      thirdCost D (changeAt R) u A B C + thirdCost D (afterAdd R) v A B C := by
    funext A B C
    simp only [blockThree,activeTriple,weightedTriples,u,v,thirdCost,add_mul,mul_assoc]
  have hp : blockTwo T (activePair D R ρ) = fun A B =>
      thirdRate D (changeAt R) u A B + thirdRate D (afterAdd R) v A B := by
    funext A B
    simp only [blockTwo,activePair,weightedPairs,u,v,thirdRate,add_mul,mul_assoc]
  simp_rw [ht,hp,triAll_add,pair_add]
  rw [Weighted.eval_add,third_isometry D _ _ hb,third_isometry D _ _ hb,Weighted.eval_add,mul_add]

end Mott.Wind.Mobile
