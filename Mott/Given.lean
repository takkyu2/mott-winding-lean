module

public import Mott.Coins
public import Mathlib.Algebra.BigOperators.Field

/-! # Conditional means on finite probability spaces -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

namespace Weighted
variable {Ω Γ : Type} (P : Weighted Ω) (H : Ω → Γ) {x y : Ω}

def evidence (x : Ω) := P.event (fun y => H y = H x)

def given (x : Ω) : Weighted Ω where
  dom := P.dom.filter fun y => H y = H x
  w y := P.w y / P.evidence H x
  nonneg y hy := div_nonneg (P.nonneg y (mem_filter.mp hy).1) (P.event_nonneg _)

theorem mem_given : y ∈ (P.given H x).dom ↔ y ∈ P.dom ∧ H y = H x := mem_filter

theorem given_eq (h : H x = H y) : P.given H x = P.given H y := by
  simp only [given,evidence,h]

theorem eval_given (x : Ω) (f : Ω → ℝ) :
    (P.given H x).eval f = P.eval (fun y => f y * flag (H y = H x)) / P.evidence H x := by
  simp only [eval,given,flag,mul_ite,mul_one,mul_zero,← sum_filter,div_mul_eq_mul_div,sum_div]

theorem total_given (h : 0 < P.evidence H x) : (P.given H x).total = 1 := by
  have he := P.eval_given H x (fun _ => 1)
  rw [eval_const,one_mul] at he
  simp only [one_mul] at he
  exact he.trans (div_self h.ne')

theorem tower (hp : ∀ x ∈ P.dom, 0 < P.evidence H x) (f : Ω → ℝ) :
    P.eval (fun x => (P.given H x).eval f) = P.eval f := by
  let g := fun x y => P.w x * ((P.given H x).w y * f y)
  have he (x y : Ω) (hy : H y = H x) :
      g x y = P.w y * f y * (P.given H y).w x := by
    simp only [g,given,evidence,hy]; ring
  change (∑ x ∈ P.dom, P.w x * ∑ y ∈ (P.given H x).dom, (P.given H x).w y * f y) = _
  simp only [mul_sum]
  change (∑ x ∈ P.dom, ∑ y ∈ P.dom.filter (fun y => H y = H x), g x y) = _
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  calc
    _ = ∑ x ∈ (P.given H y).dom, P.w y * f y * (P.given H y).w x := by
      simp only [given,sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : H y = H x
      · rw [ite_eq_left h,ite_eq_left h.symm]; exact he x y h
      rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    _ = _ := by rw [← mul_sum,show ∑ x ∈ (P.given H y).dom, (P.given H y).w x = 1 from
      P.total_given H (hp y hy),mul_one]

theorem eval_fixed {a : ℝ} {f : Ω → ℝ} (ht : P.total = 1) (h : ∀ x ∈ P.dom, f x = a) :
    P.eval f = a := (P.eval_congr (g := fun _ => a) h).trans (by rw [eval_const,ht,mul_one])

theorem eval_between {f : Ω → ℝ} (ht : P.total = 1) (h : ∀ x ∈ P.dom, f x ∈ Set.Icc (0:ℝ) 1) :
    P.eval f ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨P.eval_nonneg fun x hx => (h x hx).1,?_⟩
  exact (P.eval_mono (g := fun _ => 1) fun x hx => (h x hx).2).trans_eq (by rw [eval_const,ht,mul_one])

end Weighted

namespace Coins
variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] (C : Coins ι) (H : Toss ι → Γ)

theorem evidence_pos (x : Toss ι) : 0 < C.law.evidence H x :=
  C.eval_pos (f := fun y => flag (H y = H x)) (fun _ => flag_nonneg _) (x := x)
    (by rw [flag_one rfl]; exact zero_lt_one)

theorem total_given (x : Toss ι) : (C.law.given H x).total = 1 :=
  C.law.total_given H (C.evidence_pos _ _)

theorem tower (f : Toss ι → ℝ) : C.law.eval (fun x => (C.law.given H x).eval f) =
    C.law.eval f := C.law.tower _ (fun _ _ => C.evidence_pos _ _) _

omit [Fintype ι] [DecidableEq ι] in
theorem prob_pair (i : ι) : C.p i false + C.p i true = 1 := by
  simpa only [Fintype.sum_bool,add_comm] using C.prob i

theorem marginal (i : ι) (b : Bool) : C.law.eval (fun x => flag (x i = b)) = C.p i b := by
  let k := fun j a => C.p j a * (if j = i then flag (a = b) else 1)
  have hk (x : Toss ι) : (∏ j, k j (x j)) = C.law.w x * flag (x i = b) := by
    simp only [k,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]; rfl
  have hh (j : ι) : (∑ a, k j a) = if j = i then C.p i b else 1 := by
    by_cases hj : j = i
    · subst j; simp [k,flag]
    simp only [k,ite_eq_right hj,mul_one,C.prob]
  change (∑ x : Toss ι, C.law.w x * flag (x i = b)) = _
  simp only [← hk,← Fintype.prod_sum k,hh,prod_ite_eq',mem_univ,ite_true]

theorem independent {g : Toss ι → ℝ} {i : ι} (hg : Ignores {i} g) (b : Bool) :
    C.law.eval (fun x => flag (x i = b) * g x) = C.p i b * C.law.eval g := by
  rw [← C.avg_test {i} _ hg]
  have he (x) : C.avg {i} (fun y => flag (y i = b)) x = C.p i b := by
    simp only [avg,mix,mem_singleton,ite_true,C.marginal]
  simp only [he,Weighted.eval_mul]

end Coins
end Mott
