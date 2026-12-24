module

public import Mott.Sample
public import Mathlib.Algebra.BigOperators.Field

/-! # Finite product laws and deterministic observation of each entry -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {ι E U Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Fintype U]


def weightOf (c : ι → U → ℝ) (x : ι → U) := ∏ i, c i (x i)

theorem weight_sum (c : ι → U → ℝ) :
    ∑ x, weightOf c x = ∏ i, ∑ u, c i u := (Fintype.prod_sum c).symm

theorem weight_observe (c : ι → U → ℝ) (p : ι → E → ℝ) (f : ι → U → E)
    (h : ∀ i e, ∑ u, c i u * flag (f i u = e) = p i e) (g : (ι → E) → ℝ) :
    ∑ x, weightOf c x * g (fun i => f i (x i)) = ∑ y, weightOf p y * g y := by
  have he (x : ι → U) (y : ι → E) :
      ∏ i, (c i (x i) * flag (f i (x i) = y i)) =
        weightOf c x * flag ((fun i => f i (x i)) = y) := by
    rw [prod_mul_distrib]
    refine congrArg (weightOf c x * ·) ?_
    by_cases hxy : (fun i => f i (x i)) = y
    · subst y; simp [flag_one]
    rw [flag_zero hxy]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    exact prod_eq_zero (mem_univ i) (flag_zero hi)
  have hp (y : ι → E) :
      weightOf p y = ∑ x, weightOf c x * flag ((fun i => f i (x i)) = y) := by
    rw [weightOf,← prod_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => h i (y i))]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun x _ => he x y
  simp only [hp,sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun y x =>
    weightOf c x * flag ((fun i => f i (x i)) = y) * g y)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (fun i => f i (x i)) (mem_univ _),flag_one rfl,mul_one]
  exact fun y _ hn => by rw [flag_zero (Ne.symm hn),mul_zero,zero_mul]

/-- A probability mass function with finite sample type. -/
structure PM (E : Type) [Fintype E] where
  p : E → ℝ
  nonneg : ∀ e, 0 ≤ p e
  mass : ∑ e, p e = 1

namespace PM
variable (P : PM E)

def law : Weighted E := ⟨univ,P.p,fun e _ => P.nonneg e⟩

@[simp] theorem total : P.law.total = 1 := P.mass

def rows (ι : Type) [Fintype ι] [DecidableEq ι] : PM (ι → E) where
  p := weightOf fun _ => P.p
  nonneg _ := prod_nonneg fun _ _ => P.nonneg _
  mass := by rw [weight_sum]; simp [P.mass]

variable {P}

def observe (P : PM E) (f : E → U) : PM U where
  p y := ∑ x, P.p x * flag (f x = y)
  nonneg _ := sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (flag_nonneg _)
  mass := by
    rw [sum_comm]
    have he (x : E) : ∑ y : U, P.p x * flag (f x = y) = P.p x := by
      rw [sum_eq_single_of_mem (f x) (mem_univ _),flag_one rfl,mul_one]
      exact fun y _ hn => by rw [flag_zero (Ne.symm hn),mul_zero]
    rw [sum_congr rfl (fun x _ => he x)]; exact P.mass

theorem observe_eval (P : PM E) (f : E → U) (g : U → ℝ) :
    (P.observe f).law.eval g = P.law.eval (fun x => g (f x)) := by
  simp only [Weighted.eval,law,observe,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (f x) (mem_univ _),flag_one rfl,mul_one]
  exact fun y _ hn => by rw [flag_zero (Ne.symm hn),mul_zero,zero_mul]

theorem rows_observe (P : PM E) (f : E → U) (g : (ι → U) → ℝ) :
    ((P.observe f).rows ι).law.eval g =
      (P.rows ι).law.eval (fun x => g (fun i => f (x i))) :=
  (weight_observe (fun _ => P.p) (fun _ => (P.observe f).p) (fun _ => f)
    (fun _ _ => rfl) g).symm

theorem equal {P Q : PM E} (h : ∀ x, P.p x = Q.p x) : P = Q := by
  cases P; cases Q
  simp only at h
  congr
  exact funext h

end PM
end Mott
