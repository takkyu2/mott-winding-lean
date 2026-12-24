module

public import Mott.Words

/-! # Reading any ordered subarray without replacement from a product measure -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq γ] [Fintype E] [Fintype U]


namespace PM

theorem reindex (P : PM E) (e : ι ≃ κ) (f : (ι → E) → ℝ) :
    (P.rows κ).law.eval (fun x => f (x ∘ e)) = (P.rows ι).law.eval f := by
  simp only [law,rows,Weighted.eval,weightOf]
  rw [← (e.arrowCongr (Equiv.refl E)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.comp_def,arrowCongr_apply,refl_apply]
  rw [← e.prod_comp (fun k => P.p (x (e.symm k)))]
  simp

theorem inl_eval (P : PM E) (f : (ι → E) → ℝ) :
    (P.rows (ι ⊕ κ)).law.eval (fun x => f (x ∘ Sum.inl)) = (P.rows ι).law.eval f := by
  simp only [law,rows,Weighted.eval,weightOf]
  rw [← (sumArrowEquivProdArrow ι κ E).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have hm : (∑ y : κ → E, ∏ i, P.p (y i)) = 1 := (P.rows κ).mass
  simp only [Fintype.prod_sum_type,sumArrowEquivProdArrow_symm_apply_inl,
    sumArrowEquivProdArrow_symm_apply_inr,Function.comp_def,← sum_mul,← mul_sum,hm,mul_one]

theorem pull (P : PM E) (e : ι ↪ κ) (f : (ι → E) → ℝ) :
    (P.rows κ).law.eval (fun x => f (x ∘ e)) = (P.rows ι).law.eval f := by
  let γ := {k : κ // k ∉ Set.range e}
  let s : ι ⊕ γ ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl γ)).trans
      (Equiv.sumCompl (fun k => k ∈ Set.range e))
  have h : (s ∘ Sum.inl) = e := rfl
  rw [← P.inl_eval (κ := γ) f,← P.reindex s]
  exact Weighted.eval_congr _ fun x _ => by rw [Function.comp_assoc,h]

theorem row_word (P : PM E) (e : Fin n ↪ ι) (f : List E → ℝ) :
    (P.rows ι).law.eval (fun x => f (List.ofFn (x ∘ e))) = (P.words n).eval f := by
  rw [words_eval]
  exact P.pull e (fun y => f (List.ofFn y))

theorem row_pair (P : PM E) (Q : PM U) (R : PM (E × U))
    (h : ∀ a b, R.p (a,b) = P.p a * Q.p b) (f : (ι → E × U) → ℝ) :
    (P.rows ι).law.eval (fun x => (Q.rows ι).law.eval fun y => f (fun i => (x i,y i))) =
      (R.rows ι).law.eval f := by
  simp only [law,rows,Weighted.eval,weightOf]
  rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ => E) (fun _ => U)).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change _ = (∏ i, R.p (x i,y i)) * f (fun i => (x i,y i))
  simp only [h,prod_mul_distrib,mul_assoc]

end PM

def bit : PM Bool := ⟨fun _ => 1/2,fun _ => by norm_num,by norm_num⟩

theorem bit_rows (ι : Type) [Fintype ι] [DecidableEq ι] :
    (bit.rows ι).law = (fair ι).law := rfl

end Mott
