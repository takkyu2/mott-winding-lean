module

public import Mott.Opening

/-! # Marking a single substep of an initial segment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Steps

variable {S U : Type} {p T : ℕ}

def mark (A q : Matrix S S ℝ) : Matrix S S ℝ := Matrix.of fun x y => A x y * q x y

def read (q : Matrix S S ℝ) (x : S) (v : Fin T → S) (i : Fin T) :=
  q (start x v i) (v i)

variable [Fintype S] [DecidableEq S]

theorem sum_mark (A q C : Matrix S S ℝ) (x y : S) (i : Fin T) :
    (∑ v : Fin T → S, weight A x v * C (finish x v) y * read q x v i) =
      (A^i.val * mark A q * (A^(T-1-i.val)*C)) x y := by
  induction T generalizing x with
  | zero => exact Fin.elim0 i
  | succ T ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (T+1) => S)).sum_comp,Fintype.sum_prod_type]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,pow_zero,one_mul,Nat.sub_zero,Nat.add_sub_cancel]
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_suffix,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      change weight A x (Fin.cons u v) * C (finish x (Fin.cons u v)) y *
        read q x (Fin.cons u v) 0 = _
      rw [weight_cons,finish_cons,read,start_zero,Fin.cons_zero,mark,of_apply]
      ring
    | succ i =>
      rw [Fin.val_succ,pow_succ',Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_apply,
        show T+1-1-(i.val+1) = T-1-i.val by omega]
      refine sum_congr rfl fun u _ => ?_
      rw [← Matrix.mul_assoc (A^i.val),← ih,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      change weight A x (Fin.cons u v) * C (finish x (Fin.cons u v)) y *
        read q x (Fin.cons u v) i.succ = _
      rw [weight_cons,finish_cons,read,start_succ,Fin.cons_succ,read]
      ring

end Mott.Steps

namespace Mott
variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} {A C q : LabelKernel S p}

omit [Fintype S] [DecidableEq S] in
theorem Anonymous.mark (ha : Anonymous A) (hq : Anonymous q) : Anonymous (Steps.mark A q) := by
  intro x y σ
  simp [Steps.mark,ha x y σ,hq x y σ]

omit [DecidableEq S] in
theorem symTrace_rotate (ha : Anonymous A) (C : LabelKernel S p) :
    symTrace (A*C) = symTrace (C*A) := by
  refine congrArg (· / (p.factorial : ℝ)) (sum_congr rfl fun σ _ => ?_)
  simp only [insertedTrace,Matrix.mul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  let e : Config S p ≃ Config S p := Equiv.arrowCongr σ.symm (Equiv.refl S)
  rw [← Equiv.sum_comp e (fun x => C y x * A x (y ∘ σ))]
  exact sum_congr rfl fun x _ =>
    (mul_comm _ _).trans (congrArg (C y (x ∘ σ) * ·) (ha x y σ).symm)

theorem opening_mark (ha : ∀ x y, 0 ≤ A x y) (hc : ∀ x y, 0 ≤ C x y)
    (he : Anonymous A) (hf : Anonymous C) (hq : Anonymous q) (i : Fin T) :
    (opening T ha hc).eval (fun z => Steps.read q (place z.1.1) z.2 i) =
      symTrace (A^i.val * Steps.mark A q * (A^(T-1-i.val)*C)) := by
  have hn := ((he.pow i.val).mul (he.mark hq)).mul ((he.pow (T-1-i.val)).mul hf)
  rw [symTrace_slot hn]
  simp only [Weighted.eval,opening,Fintype.sum_prod_type,div_mul_eq_mul_div,← sum_div,
    Steps.sum_mark,wire]

def Steps.tally (q : LabelKernel S p) (z : Strip S p T) :=
  ∑ i, Steps.read q (place z.1.1) z.2 i

theorem opening_tally {J : ℕ} (ha : ∀ x y, 0 ≤ A x y)
    (he : Anonymous A) (hq : Anonymous q) (ht : T ≤ J) :
    (opening T ha (entries_pow_nonneg ha (J-T))).eval (Steps.tally q) =
      T * symTrace (Steps.mark A q * A^(J-1)) := by
  unfold Steps.tally
  rw [Weighted.eval_sum]
  have hu (i : Fin T) : (opening T ha (entries_pow_nonneg ha (J-T))).eval
      (fun z => Steps.read q (place z.1.1) z.2 i) = symTrace (Steps.mark A q * A^(J-1)) := by
    rw [opening_mark ha _ he (he.pow _) hq,Matrix.mul_assoc,symTrace_rotate (he.pow _),
      Matrix.mul_assoc,← pow_add,← pow_add,show T-1-i.val+(J-T)+i.val=J-1 by omega]
  simp only [hu,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

end Mott
