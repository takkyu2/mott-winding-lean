module

public import Mott.Mean
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Finite unnormalized positive integration
All conditional comparisons will be made before division. -/

@[expose] public section
noncomputable section
open Classical Finset

namespace Mott

def flag (a : Prop) : ℝ := if a then 1 else 0

theorem flag_one {a : Prop} (h : a) : flag a = 1 := ite_eq_left h
theorem flag_zero {a : Prop} (h : ¬a) : flag a = 0 := ite_eq_right h
theorem flag_nonneg (a : Prop) : 0 ≤ flag a := by unfold flag; split <;> norm_num
theorem flag_mono {a b : Prop} (h : a → b) : flag a ≤ flag b := by
  by_cases ha : a
  · rw [flag_one ha,flag_one (h ha)]
  rw [flag_zero ha]; exact flag_nonneg _

structure Weighted (Ω : Type) where
  dom : Finset Ω
  w : Ω → ℝ
  nonneg : ∀ u ∈ dom, 0 ≤ w u

namespace Weighted
variable {Ω : Type} (P : Weighted Ω)

def eval (f : Ω → ℝ) := ∑ u ∈ P.dom, P.w u * f u
def total := ∑ u ∈ P.dom, P.w u
def event (A : Ω → Prop) := P.eval (fun u => if A u then 1 else 0)
def level (Q : Ω → ℤ) (q : ℤ) := P.event fun u => Q u = q

theorem eval_const (a : ℝ) : P.eval (fun _ => a) = a * P.total := by
  rw [mul_comm,total,sum_mul]; rfl

theorem eval_add (f g : Ω → ℝ) :
    P.eval (fun u => f u + g u) = P.eval f + P.eval g := by
  simp only [eval,mul_add,sum_add_distrib]

theorem eval_sub (f g : Ω → ℝ) :
    P.eval (fun u => f u - g u) = P.eval f - P.eval g := by
  simp only [eval,mul_sub,sum_sub_distrib]

theorem eval_mul (a : ℝ) (f : Ω → ℝ) :
    P.eval (fun u => a * f u) = a * P.eval f := by
  simp only [eval,mul_sum,mul_left_comm a]

theorem eval_neg (f : Ω → ℝ) : P.eval (fun u => -f u) = -P.eval f := by
  simp only [eval,mul_neg,sum_neg_distrib]

theorem eval_sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) :
    P.eval (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, P.eval (f i) := by
  simp only [eval,mul_sum]; exact sum_comm

theorem eval_congr {f g : Ω → ℝ} (he : ∀ u ∈ P.dom, f u = g u) : P.eval f = P.eval g :=
  sum_congr rfl fun u hu => congrArg (_ * ·) (he u hu)

theorem eval_mono {f g : Ω → ℝ} (he : ∀ u ∈ P.dom, f u ≤ g u) : P.eval f ≤ P.eval g :=
  sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (he u hu) (P.nonneg u hu)

theorem eval_nonneg {f : Ω → ℝ} (he : ∀ u ∈ P.dom, 0 ≤ f u) : 0 ≤ P.eval f :=
  sum_nonneg fun u hu => mul_nonneg (P.nonneg u hu) (he u hu)

theorem total_nonneg : 0 ≤ P.total := sum_nonneg P.nonneg

theorem event_nonneg (A : Ω → Prop) : 0 ≤ P.event A :=
  P.eval_nonneg fun _ _ => by split <;> norm_num

theorem event_mono {A B : Ω → Prop} (hab : ∀ u ∈ P.dom, A u → B u) :
    P.event A ≤ P.event B := by
  apply P.eval_mono
  intro u hu
  by_cases ha : A u
  · simp [ha,hab u hu ha]
  · simp [ha]; split <;> norm_num

theorem event_le (A : Ω → Prop) : P.event A ≤ P.total := by
  have h : P.event A ≤ P.eval (fun _ => 1) :=
    P.eval_mono fun _ _ => by split <;> norm_num
  simpa only [eval_const,one_mul] using h

theorem level_nonneg (Q : Ω → ℤ) (q : ℤ) : 0 ≤ P.level Q q := P.event_nonneg _

theorem event_flag (A : Ω → Prop) : P.event A = P.eval (fun u => flag (A u)) := rfl

theorem split_level (Q : Ω → ℤ) (A : Ω → Prop) (s : Finset ℤ)
    (hs : ∀ u ∈ P.dom, A u → Q u ∈ s) :
    P.event A = ∑ q ∈ s, P.event (fun u => Q u = q ∧ A u) := by
  simp only [event_flag]
  rw [← P.eval_sum s (fun q u => flag (Q u = q ∧ A u))]
  refine P.eval_congr fun u hu => ?_
  by_cases ha : A u
  · rw [flag_one ha, sum_eq_single_of_mem (Q u) (hs u hu ha)]
    · exact (flag_one ⟨rfl,ha⟩).symm
    · exact fun q _ h => flag_zero (fun he => h he.1.symm)
  rw [flag_zero ha]
  exact (sum_eq_zero fun _ _ => flag_zero (fun he => ha he.2)).symm

end Weighted

namespace Catalogue
variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w : Ω → ℝ}

def law (hw : ∀ p, 0 ≤ w p) (D : Finset V) : Weighted (Finset Ω) where
  dom := F.bags D
  w A := ∏ p ∈ A, w p
  nonneg _ _ := prod_nonneg fun p _ => hw p

theorem law_eval (hw : ∀ p, 0 ≤ w p) (D : Finset V) (g : Finset Ω → ℝ) :
    (F.law hw D).eval g = F.massOn w D g := rfl

theorem law_total (hw : ∀ p, 0 ≤ w p) (D : Finset V) :
    (F.law hw D).total = F.partition w D := rfl

end Catalogue
end Mott
