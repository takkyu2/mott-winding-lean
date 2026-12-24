module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # A differentiated exponential generating function with geometric coefficient bounds -/

@[expose] public section
noncomputable section
open Filter
namespace Mott.Wind.Time

variable {a : ℕ → ℝ} {K : ℝ} {n : ℕ}

def term (a : ℕ → ℝ) (n : ℕ) (u : ℝ) := (u^n / (n.factorial:ℝ)) * a n

def series (a : ℕ → ℝ) (u : ℝ) := ∑' n, term a n u

theorem norm_term {x R : ℝ} (hx : |x| ≤ R) (ha : |a n| ≤ K^n) :
    ‖term a n x‖ ≤ (R*K)^n / n.factorial := by
  rw [term,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,Nat.abs_cast,mul_pow,mul_div_right_comm]
  exact mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hx n) (by positivity)) ha (abs_nonneg _)
    (by have := (abs_nonneg x).trans hx; positivity)

theorem series_sum (ha : ∀ n, |a n| ≤ K^n) (u : ℝ) :
    HasSum (fun n => term a n u) (series a u) :=
  (Summable.of_norm_bounded (Real.summable_pow_div_factorial (|u| * K))
    (fun n => norm_term le_rfl (ha n))).hasSum

theorem series_zero (a : ℕ → ℝ) : series a 0 = a 0 := by
  rw [series,tsum_eq_single 0]
  · simp [term]
  intro n hn
  simp [term,zero_pow hn]

theorem term_deriv (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (term a (n+1)) (term (fun j => a (j+1)) n x) x := by
  have h := ((hasDerivAt_pow (n+1) x).div_const ((n+1).factorial:ℝ)).mul_const (a (n+1))
  have he : ((↑(n+1:ℕ) : ℝ) * x^(n+1-1)) / ((n+1).factorial:ℝ) = x^n/n.factorial := by
    rw [Nat.factorial_succ,Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [he] at h
  exact h

theorem series_deriv (ha : ∀ n, |a n| ≤ K^n) (u : ℝ) :
    HasDerivAt (series a) (series (fun j => a (j+1)) u) u := by
  let R := |u| + 1
  have hr : 0 < R := by unfold R; positivity
  have hu : u ∈ Set.Ioo (-R) R := abs_lt.mp (lt_add_one _)
  let g := fun n => term a (n+1)
  let d := fun n => term (fun j => a (j+1)) n
  have he : series a = fun x => a 0 + ∑' n, g n x := by
    funext x
    rw [series,(series_sum ha x).summable.tsum_eq_zero_add]
    simp [g,term]
  have hs : Summable (fun n => g n u) :=
    (summable_nat_add_iff 1).mpr (series_sum ha u).summable
  have hb (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-R) R) :
      ‖d n x‖ ≤ (R*K)^n / n.factorial * K := by
    have h := pow_le_pow_left₀ (abs_nonneg x) (abs_lt.mpr hx).le n
    have hc := ha (n+1)
    rw [pow_succ] at hc
    rw [show d n x = x^n/n.factorial * a (n+1) by rfl,Real.norm_eq_abs,
      abs_mul,abs_div,abs_pow,Nat.abs_cast,mul_pow,mul_div_right_comm,mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_right h (by positivity)) hc (abs_nonneg _)
      (by positivity)
  have hd := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d)
    ((Real.summable_pow_div_factorial (R*K)).mul_right K)
    isOpen_Ioo isPreconnected_Ioo (fun n x _ => term_deriv a n x) hb hu hs hu
  rw [he]
  exact hd.const_add _

end Mott.Wind.Time
