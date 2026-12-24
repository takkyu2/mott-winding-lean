module

public import Winding.Dissipation

/-! # The two-loop coefficient for a prescribed wire set

This proof uses the switch coupling instead of differentiating a
determinant. It does not condition the physical law on zero total winding.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {B : Finset α} {q d : α → ℝ}

def pairCost (f : Perm α) (B : Finset α) (e : α) (d : α → ℝ) :=
  if Twin f B e then (∑ z ∈ B \ loop f e, d z)^2 else 0

def revenue (f : Perm α) (B : Finset α) (e : α) (q : α → ℝ) (z : α) :=
  2 * q z * voltage f B e q z + q z ^ 2 * flag (loop f e = B)

theorem revenue_sum (he : e ∈ B) (d : α → ℝ) (f : Perm α) :
    ∑ z ∈ B, revenue f B e (centered B e d) z = 2 * pairCost f B e d := by
  let q := centered B e d
  have hq : ∑ z ∈ B, q z = 0 := centered_sum he d
  by_cases hc : loop f e = B
  · have hi : B ∈ loops f := hc ▸ listed _ _
    have hn : ¬Twin f B e := fun h => h.different hc
    rw [pairCost,ite_eq_right hn,mul_zero]
    let v := primitive f B e q
    calc
      _ = ∑ z ∈ B, (v (f z)^2 - v z^2) := by
        refine sum_congr rfl fun z hz => ?_
        have hh : v (f z) = v z + q z := primitive_step hc hq hz
        rw [revenue,voltage,ite_eq_left hc,flag_one hc,hh]
        dsimp [v,q]
        ring
      _ = 0 := by rw [sum_sub_distrib,loop_sum hi (fun z => v z^2),sub_self]
  by_cases ht : Twin f B e
  · have hn : e ∉ B \ loop f e := fun h => (mem_sdiff.mp h).2 (own _ _)
    let D := B \ loop f e
    have hw : ∑ z ∈ D, q z = ∑ z ∈ D, d z := centered_off hn _ _
    have hs : B.filter (fun z => z ∈ D) = D := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (show D ⊆ B from sdiff_subset)]
    calc
      _ = ∑ z ∈ B, if z ∈ D then 2 * q z * (∑ u ∈ D, q u) else 0 := by
        refine sum_congr rfl fun z _ => ?_
        unfold D
        by_cases hz : z ∈ B \ loop f e <;> simp [revenue,voltage,hc,ht,flag,hz,q]
      _ = _ := by
        rw [← sum_filter,hs,← sum_mul,← mul_sum,hw,pairCost,ite_eq_left ht]
        unfold D
        ring
  simp [revenue,voltage,pairCost,hc,ht,flag]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) {c : Toss ι}

theorem marked_identity (hb : D.Built) (hc : loop (D.run c) e = B) (d : α → ℝ) :
    chance D B e * energy D B e (centered B e d) =
      2 * (fair ι).law.eval (fun a => pairCost (D.run a) B e d) := by
  have he : e ∈ B := hc ▸ own _ _
  have hp := chance_pos D hc
  let q := centered B e d
  have hw (z : α) :
      chance D B e * (2 * q z * field D B e q z + q z ^ 2) =
        (fair ι).law.eval (fun a => revenue (D.run a) B e q z) := by
    rw [mul_add,mul_left_comm,field,mul_div_cancel₀ _ hp.ne']
    unfold revenue
    rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,mul_comm (chance _ _ _)]
    rfl
  rw [energy_formula D hb hc (centered_sum he _), mul_sum, sum_congr rfl (fun z _ => hw z),
    ← Weighted.eval_sum _ B (fun z a => revenue (D.run a) B e q z),← Weighted.eval_mul]
  exact Weighted.eval_congr _ fun a _ => revenue_sum he d _

def possible (e : α) := univ.image (fun a => loop (D.run a) e)

def markedEnergy (d : α → ℝ) (e : α) (c : Toss ι) :=
  let B := loop (D.run c) e
  energy D B e (centered B e d)

theorem markedEnergy_nonneg (d : α → ℝ) (e : α) (c : Toss ι) :
    0 ≤ markedEnergy D d e c := energy_nonneg _ _ _ _

theorem marked_sum (hb : D.Built) (e : α) (d : α → ℝ) :
    (fair ι).law.eval (markedEnergy D d e) =
      2 * (fair ι).law.eval (fun a => ∑ B ∈ possible D e, pairCost (D.run a) B e d) := by
  let g := fun B : Finset α => energy D B e (centered B e d)
  have hx (a : Toss ι) : markedEnergy D d e a =
      ∑ B ∈ possible D e, g B * flag (loop (D.run a) e = B) := by
    have hi : loop (D.run a) e ∈ possible D e := mem_image_of_mem _ (mem_univ a)
    simp [flag, mul_ite, hi,markedEnergy,g]
  conv_lhs => rw [Weighted.eval_congr _ (fun a _ => hx a)]
  rw [Weighted.eval_sum,Weighted.eval_sum,mul_sum]
  refine sum_congr rfl fun B hB => ?_
  obtain ⟨a,_,ha⟩ := mem_image.mp hB
  rw [Weighted.eval_mul,mul_comm]
  exact marked_identity D hb ha d

end Mott.Wind
