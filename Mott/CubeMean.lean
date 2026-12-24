module

public import Mott.Face

/-! # Three-dimensional decay in the parent-to-parent comparison -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid
variable {b : ℕ} {i j : Axis} {x y z : Site b} {A : Finset (Site b)}

variable {f g h r : Site b → ℝ} {B : Finset (Site b)}

variable {d : ℝ}


def mean (f : Site b → ℝ) := (∑ x, f x) / (b:ℝ)^3

theorem mean_scale (hb : 0 < b) (f : Site b → ℝ) :
    mean f * (b:ℝ)^3 = ∑ x, f x := div_mul_cancel₀ _ (by positivity)

theorem mean_constant (hb : 0 < b) {c : ℝ} (hf : ∀ x, f x = c) :
    mean f = c := by
  apply mul_right_cancel₀ (show (b:ℝ)^3 ≠ 0 by positivity)
  simp [mean_scale hb,hf,nsmul_eq_mul,mul_comm]

theorem Filled.local_gap (H : Filled A f h) (hd : 0 ≤ d) (hh : ∀ x, h x ≤ d)
    (hb : 3 ≤ b) (x : Site b) : |f x - mean f| ≤ 16*b*d := by
  have hp : 0 < b := by omega
  apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ)^3 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ (b:ℝ)^3 by positivity),← abs_mul,
    abs_of_nonneg (show 0 ≤ (b:ℝ)^3 by positivity),sub_mul,mean_scale hp]
  have he (a : ℝ) : a*(b:ℝ)^3 = ∑ _ : Site b, a := by
    simp [nsmul_eq_mul,mul_comm]
  rw [he,he,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => H.diameter hd hh hb _ _)

theorem total_cost (hd : 0 ≤ d) (hs : ∑ x, (h x)^2 ≤ d^2) :
    (∑ x, h x) ≤ (b:ℝ) * Real.sqrt b * d := by
  have he : (∑ x, h x)^2 ≤ (b:ℝ)^3 * d^2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [card_univ,site_card,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hh : ((b:ℝ)*Real.sqrt b*d)^2 = (b:ℝ)^3*d^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring
  rw [← hh] at he
  exact le_of_sq_le_sq he (by positivity)

theorem from_cost (hd : 0 ≤ d) (hs : ∑ x, (h x)^2 ≤ d^2) (x : Site b) :
    h x ≤ d := le_of_sq_le_sq ((single_le_sum (f := fun y => h y ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ x)).trans hs) hd

theorem Joined.decay (H : Joined i A B f g h r)
    (hb : 3 ≤ b) (hd : 0 ≤ d) (hh : ∑ x, (h x)^2 ≤ d^2) (hr : ∑ x, (r x)^2 ≤ d^2) :
    Real.sqrt b * |mean f - mean g| ≤ 142*d := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have h₁ : 1 ≤ Real.sqrt b :=
    Real.one_le_sqrt.mpr (by
      exact_mod_cast (show 1 ≤ b by omega))
  have hi := H.sum_gap hb hd (from_cost hd hh) (from_cost hd hr)
  have he : |∑ x, (f x - g x)| ≤ 142*(b:ℝ)^2*Real.sqrt b*d := by
    refine (abs_sum_le_sum_abs _ _).trans (hi.trans ?_)
    have hm := add_le_add (total_cost hd hh) (total_cost hd hr)
    linarith only [mul_le_mul_of_nonneg_left hm hp.le,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (b:ℝ)^2*d by positivity)]
  have hn : 0 < b := by omega
  rw [sum_sub_distrib,← mean_scale hn,← mean_scale hn,← sub_mul,abs_mul,
    abs_of_pos (show 0 < (b:ℝ)^3 by positivity)] at he
  apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ)^3 by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans_eq ?_
  have he' := Real.sq_sqrt hp.le
  linear_combination 142 * (b:ℝ)^2 * d * he'

theorem Joined.contract (H : Joined i A B f g h r) {s : ℝ}
    (hb : 3 ≤ b) (hs : (142*s)^2 ≤ b) (hd : 0 ≤ d)
    (hh : ∑ x, (h x)^2 ≤ d^2) (hr : ∑ x, (r x)^2 ≤ d^2) :
    s * |mean f - mean g| ≤ d := by
  have hx : 142*s ≤ Real.sqrt b := by
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact hs) (Real.sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg (mean f - mean g)),
    H.decay hb hd hh hr]

end BoxGrid
end Mott
