module

public import Mott.Given

/-! # Normalization, independent sampling and changes of variables for finite laws -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Weighted

variable {Ω A B : Type} (P : Weighted Ω)


def unit : Weighted Ω where
  dom := P.dom
  w x := P.w x / P.total
  nonneg x hx := div_nonneg (P.nonneg x hx) P.total_nonneg

theorem unit_total (h : 0 < P.total) : P.unit.total = 1 := by
  simp only [unit,total,← sum_div]
  exact div_self h.ne'

theorem unit_eval (f : Ω → ℝ) : P.unit.eval f = P.eval f / P.total := by
  simp only [eval,unit,div_mul_eq_mul_div,sum_div]

theorem unit_event (f : Ω → Prop) : P.unit.event f = P.event f / P.total :=
  P.unit_eval _

theorem eval_swap (Q : Weighted A) (g : Ω → A → ℝ) :
    P.eval (fun x => Q.eval (g x)) = Q.eval (fun y => P.eval fun x => g x y) := by
  simp only [eval,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval_right (a : ℝ) (f : Ω → ℝ) : P.eval (fun x => f x * a) = P.eval f * a := by
  simp only [eval,sum_mul,mul_assoc]

def joint (Q : Ω → Weighted A) : Weighted (Ω × A) where
  dom := (P.dom.sigma fun x => (Q x).dom).map (Equiv.sigmaEquivProd Ω A).toEmbedding
  w xy := P.w xy.1 * (Q xy.1).w xy.2
  nonneg := by
    intro xy h
    obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_map.mp h
    obtain ⟨hx,hy⟩ := mem_sigma.mp hh
    exact mul_nonneg (P.nonneg x hx) ((Q x).nonneg y hy)

theorem mem_joint {Q : Ω → Weighted A} {x : Ω} {y : A} :
    (x,y) ∈ (P.joint Q).dom ↔ x ∈ P.dom ∧ y ∈ (Q x).dom := by
  change Equiv.sigmaEquivProd Ω A ⟨x,y⟩ ∈
    (P.dom.sigma fun x => (Q x).dom).map (Equiv.sigmaEquivProd Ω A).toEmbedding ↔ _
  rw [mem_map]
  simp only [Equiv.toEmbedding_apply,Equiv.apply_eq_iff_eq,exists_eq_right,mem_sigma]

theorem joint_eval (Q : Ω → Weighted A) (f : Ω × A → ℝ) :
    (P.joint Q).eval f = P.eval (fun x => (Q x).eval (fun y => f (x,y))) := by
  simp only [joint,eval,sum_map,sum_sigma,mul_sum,mul_assoc]
  rfl

theorem joint_total {Q : Ω → Weighted A} (h : ∀ x ∈ P.dom, (Q x).total = 1) :
    (P.joint Q).total = P.total := by
  rw [← one_mul (P.joint Q).total,← eval_const,joint_eval,← one_mul P.total,← P.eval_const]
  exact P.eval_congr fun x hx => by rw [eval_const,h _ hx,mul_one]

def push [DecidableEq A] (g : Ω → A) : Weighted A where
  dom := P.dom.image g
  w z := P.event fun x => g x = z
  nonneg _ _ := P.event_nonneg _

theorem push_eval [DecidableEq A] (g : Ω → A) (f : A → ℝ) :
    (P.push g).eval f = P.eval (fun x => f (g x)) := by
  change (∑ z ∈ P.dom.image g, P.event (fun x => g x = z) * f z) = _
  simp only [event_flag,← P.eval_right]
  rw [← P.eval_sum (P.dom.image g) (fun z x => flag (g x = z) * f z)]
  refine P.eval_congr fun x hx => ?_
  rw [sum_eq_single_of_mem (g x) (mem_image_of_mem g hx),flag_one rfl,one_mul]
  exact fun z _ hz => by rw [flag_zero (Ne.symm hz),zero_mul]

theorem push_total [DecidableEq A] (g : Ω → A) : (P.push g).total = P.total := by
  simpa only [eval_const,one_mul] using P.push_eval g (fun _ => 1)

def positive : Weighted Ω where
  dom := P.dom.filter fun x => P.w x ≠ 0
  w := P.w
  nonneg x hx := P.nonneg x (mem_filter.mp hx).1

theorem positive_eval (f : Ω → ℝ) : P.positive.eval f = P.eval f := by
  exact sum_subset (filter_subset _ _) (fun x hx hn =>
    mul_eq_zero_of_left (by by_contra h; exact hn (mem_filter.mpr ⟨hx,h⟩)) _)

theorem positive_total : P.positive.total = P.total := by
  simpa only [eval_const,one_mul] using P.positive_eval (fun _ => 1)

end Mott.Weighted
