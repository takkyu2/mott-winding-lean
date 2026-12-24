module

public import Mott.ArrayLaw
public import Mathlib.Data.List.OfFn

/-! # Ordered independent finite trials. Concatenation and reversal are exact. -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


namespace Weighted
variable (P : Weighted Ω)

theorem markov {f : Ω → ℝ} (hf : ∀ x ∈ P.dom, 0 ≤ f x)
    {A : Ω → Prop} {a : ℝ} (ha : ∀ x ∈ P.dom, A x → a ≤ f x) :
    a * P.event A ≤ P.eval f := by
  rw [event_flag,← eval_mul]
  refine P.eval_mono fun x hx => ?_
  by_cases h : A x
  · rw [flag_one h,mul_one]; exact ha x hx h
  rw [flag_zero h,mul_zero]; exact hf x hx

theorem event_union {ι : Type} (I : Finset ι) {g : Ω → Prop} (e : ι → Ω → Prop)
    (h : ∀ x ∈ P.dom, g x → ∃ i ∈ I, e i x) :
    P.event g ≤ ∑ i ∈ I, P.event (e i) := by
  simp only [event_flag]
  rw [← P.eval_sum I (fun i x => flag (e i x))]
  refine P.eval_mono fun x hx => ?_
  by_cases h₀ : g x
  · obtain ⟨i,hi,he⟩ := h x hx h₀
    rw [flag_one h₀]
    exact (flag_one he).symm.trans_le
      (single_le_sum (f := fun i => flag (e i x)) (fun _ _ => flag_nonneg _) hi)
  rw [flag_zero h₀]; exact sum_nonneg fun _ _ => flag_nonneg _

theorem event_or (A B : Ω → Prop) :
    P.event (fun x => A x ∨ B x) ≤ P.event A + P.event B := by
  rw [event_flag,event_flag,event_flag,← eval_add]
  refine P.eval_mono fun x _ => ?_
  by_cases ha : A x <;> by_cases hb : B x <;> simp [flag,ha,hb]

theorem const_eval (h : P.total = 1) (a : ℝ) : P.eval (fun _ => a) = a := by
  rw [P.eval_const,h,mul_one]

theorem eval_upper (h : P.total = 1) {f : Ω → ℝ} {a : ℝ}
    (hf : ∀ x ∈ P.dom, f x ≤ a) : P.eval f ≤ a :=
  (P.eval_mono (g := fun _ => a) hf).trans_eq (P.const_eval h _)

theorem eval_lower (h : P.total = 1) {f : Ω → ℝ} {a : ℝ}
    (hf : ∀ x ∈ P.dom, a ≤ f x) : a ≤ P.eval f :=
  (P.const_eval h _).symm.trans_le (P.eval_mono (f := fun _ => a) hf)

end Weighted

namespace PM
variable [Fintype E] [Fintype U] (P : PM E)

def words (n : ℕ) : Weighted (List E) := (P.rows (Fin n)).law.push List.ofFn

theorem words_eval (n : ℕ) (f : List E → ℝ) :
    (P.words n).eval f = (P.rows (Fin n)).law.eval (fun x => f (List.ofFn x)) :=
  Weighted.push_eval _ _ _

@[simp] theorem words_total (n : ℕ) : (P.words n).total = 1 := by
  rw [words,Weighted.push_total,total]

theorem words_length {l : List E} (hl : l ∈ (P.words n).dom) : l.length = n := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp hl
  exact List.length_ofFn

@[simp] theorem words_nil (f : List E → ℝ) : (P.words 0).eval f = f [] := by
  rw [words_eval]
  simp only [List.ofFn_zero,Weighted.eval_const,PM.total,mul_one]

theorem rows_cons (n : ℕ) (f : (Fin (n+1) → E) → ℝ) :
    (P.rows (Fin (n+1))).law.eval f =
      P.law.eval (fun x => (P.rows (Fin n)).law.eval (fun xs => f (Fin.cons x xs))) := by
  simp only [Weighted.eval,law,rows,weightOf]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

theorem words_cons (n : ℕ) (f : List E → ℝ) :
    (P.words (n+1)).eval f =
      P.law.eval (fun x => (P.words n).eval (fun l => f (x :: l))) := by
  rw [words_eval,rows_cons]
  refine P.law.eval_congr fun x _ => ?_
  rw [words_eval]
  exact Weighted.eval_congr _ fun y _ => by simp [List.ofFn_succ]

theorem words_append (n m : ℕ) (f : List E → ℝ) :
    (P.words (n+m)).eval f =
      (P.words n).eval (fun l => (P.words m).eval (fun r => f (l++r))) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,words_cons,words_cons]
    exact P.law.eval_congr fun x _ => ih (fun l => f (x::l))

theorem words_snoc (n : ℕ) (f : List E → ℝ) :
    (P.words (n+1)).eval f =
      (P.words n).eval (fun l => P.law.eval (fun x => f (l++[x]))) := by
  rw [words_append]
  exact Weighted.eval_congr _ fun l _ => by rw [words_cons]; simp

theorem words_reverse (n : ℕ) (f : List E → ℝ) :
    (P.words n).eval (fun l => f l.reverse) = (P.words n).eval f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [words_cons,words_snoc,Weighted.eval_swap (P.words n) P.law]
    exact P.law.eval_congr fun x _ => by
      simp only [List.reverse_cons]
      exact ih (fun l => f (l++[x]))

theorem words_map (n : ℕ) (f : E → U) (g : List U → ℝ) :
    (P.words n).eval (fun l => g (l.map f)) = ((P.observe f).words n).eval g := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [words_cons,words_cons,observe_eval]
    exact P.law.eval_congr fun x _ => by
      simp only [List.map_cons]
      exact ih (fun l => g (f x::l))

end PM
end Mott
