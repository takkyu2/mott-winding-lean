module

public import Mott.DrawWeight

/-! # Opening an arbitrary initial interval of the finite time mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Steps

variable {S U : Type} {p T : ℕ}

def atStep (x : S) (v : Fin T → S) : Fin (T+1) → S := Fin.cons x v
def start (x : S) (v : Fin T → S) (k : Fin T) := atStep x v k.castSucc
def finish (x : S) (v : Fin T → S) := atStep x v (Fin.last _)
def weight (A : Matrix S S ℝ) (x : S) (v : Fin T → S) :=
  ∏ i, A (start x v i) (v i)

@[simp] theorem start_zero (x : S) (v : Fin (T+1) → S) : start x v 0 = x := rfl

@[simp] theorem start_succ (x y : S) (v : Fin T → S) (i : Fin T) :
    start x (Fin.cons y v) i.succ = start y v i := by
  rw [start,atStep,Fin.castSucc_succ,Fin.cons_succ]; rfl

@[simp] theorem finish_cons (x y : S) (v : Fin T → S) :
    finish x (Fin.cons y v) = finish y v := by
  rw [finish,atStep,show Fin.last (T+1) = (Fin.last T).succ from rfl,Fin.cons_succ]; rfl

theorem at_map (f : S → U) (x : S) (v : Fin T → S) (i : Fin (T+1)) :
    f (atStep x v i) = atStep (f x) (f ∘ v) i := by
  cases i using Fin.cases <;> simp [atStep]

@[simp] theorem at_const (x : S) (i : Fin (T+1)) :
    atStep x (fun _ => x) i = x := by
  cases i using Fin.cases <;> simp [atStep]

theorem weight_cons (A : Matrix S S ℝ) (x y : S) (v : Fin T → S) :
    weight A x (Fin.cons y v) = A x y * weight A y v := by
  simp [weight,Fin.prod_univ_succ]

theorem weight_nonneg {A : Matrix S S ℝ} (ha : ∀ i j, 0 ≤ A i j) (x : S) (v : Fin T → S) :
    0 ≤ weight A x v := prod_nonneg (fun _ _ => ha _ _)

variable [Fintype S] [DecidableEq S]

theorem sum_weight (T : ℕ) (A : Matrix S S ℝ) (x : S) (F : S → ℝ) :
    ∑ v : Fin T → S, weight A x v * F (finish x v) = ∑ y, (A^T) x y * F y := by
  induction T generalizing x with
  | zero =>
    simp [weight,finish,atStep,Matrix.one_apply]
  | succ T ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (T+1) => S)).sum_comp,Fintype.sum_prod_type,
      pow_succ',show (∑ y, (A*A^T) x y * F y) = ∑ i, A x i * ∑ y, (A^T) i y * F y by
        simp only [Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
        rw [sum_comm]]
    refine sum_congr rfl fun i _ => ?_
    rw [← ih,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    change weight A x (Fin.cons i v) * F (finish x (Fin.cons i v)) = _
    rw [weight_cons,finish_cons,mul_assoc]

theorem sum_suffix (T : ℕ) (A B : Matrix S S ℝ) (x y : S) :
    ∑ v : Fin T → S, weight A x v * B (finish x v) y = (A^T*B) x y :=
  sum_weight T A x (fun z => B z y)

theorem sum_end (T : ℕ) (A : Matrix S S ℝ) (x y : S) :
    ∑ v : Fin T → S, weight A x v * (if finish x v = y then 1 else 0) =
      (A^T) x y := by
  rw [sum_weight T A x (fun z => if z = y then 1 else 0)]
  simp

end Mott.Steps
