module

public import Mott.Average

/-! # A deterministic budget for the jumps of a conditional mean -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}

variable {f g : Site L → ℝ}


def value (g f : Site L → ℝ) := ∑ x, g x * f x

theorem value_pos (g : Site L → ℝ) : 0 ≤ value g g := sum_nonneg fun _ _ => mul_self_nonneg _

theorem value_swap (g f : Site L → ℝ) : value g f = value f g :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem soft_pair (g f : Site L → ℝ) (e : Edge L) :
    value (soft (some e) g) f - value g f =
      (g (src e) - g (dst e)) * (f (dst e) - f (src e))/2 := by
  let h := fun x => soft (some e) g x * f x - g x * f x
  have he : ∑ x ∈ ({src e,dst e} : Finset _), h x = ∑ x, h x := by
    apply sum_subset (subset_univ _)
    intro x _ hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    simp only [h,soft,exchange,swap_apply_of_ne_of_ne hn.1 hn.2]; ring
  rw [value,value,← sum_sub_distrib,← he]
  by_cases hh : src e = dst e
  · simp [h,soft,exchange,hh]
  rw [sum_pair hh]
  simp only [h,soft,exchange,swap_apply_left,swap_apply_right]; ring

theorem idle (g : Site L → ℝ) : soft none g = g := by
  funext x; simp [soft,exchange]

theorem adjoint (c : Chime L) (g f : Site L → ℝ) : value (soft c g) f = value g (soft c f) := by
  cases c with
  | none => rw [idle,idle]
  | some e =>
    rw [value_swap g (soft _ _)]
    have hh := soft_pair f g e
    rw [value_swap f g] at hh
    linarith only [hh,soft_pair g f e]

theorem energy_drop (g : Site L → ℝ) (e : Edge L) :
    value g g - value (soft (some e) g) (soft (some e) g) =
      (g (src e) - g (dst e))^2 / 2 := by
  have hh := soft_pair g (soft (some e) g) e
  have he : soft (some e) g (dst e) = soft (some e) g (src e) := by
    simp [soft,exchange,add_comm]
  rw [value_swap g (soft _ _),he] at hh
  linarith only [hh,soft_pair g g e]

theorem soft_le (c : Chime L) (g : Site L → ℝ) :
    value (soft c g) (soft c g) ≤ value g g := by
  cases c with
  | none => rw [idle]
  | some e => exact sub_nonneg.mp ((div_nonneg (sq_nonneg _) zero_le_two).trans_eq
      (energy_drop g e).symm)

theorem drift_sq (hf : Gentle f) (g : Site L → ℝ) (c : Chime L) :
    2 * (value (soft c g) f - value g f)^2 ≤ value g g - value (soft c g) (soft c g) := by
  cases c with
  | none => simp [idle]
  | some e =>
    rw [soft_pair,energy_drop,mul_div_assoc,mul_pow,div_pow]
    have he : (f (dst e) - f (src e))^2 ≤ 1 := by
      nlinarith [sq_abs (f (dst e) - f (src e)),hf.edge e,abs_nonneg (f (dst e) - f (src e))]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (g (src e) - g (dst e)))]

theorem exp_penalty {d t : ℝ} (h : 2*t^2 ≤ d) (hu : d ≤ 1) :
    Real.exp (t/2-d/4) ≤ 1 + t/2 := by
  have ht : -1 ≤ t := by nlinarith
  have hp : 0 < 1 + t/2 := by linarith
  rw [← Real.le_log_iff_exp_le hp]
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at he
  have h₁ : t/2-d/4 ≤ 1 - (1+t/2)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ hp]
    linarith only [h,mul_nonneg (show 0 ≤ d by nlinarith) (show 0 ≤ 1+t by linarith)]
  linarith

theorem soft_exp (hf : Gentle f) (hg : value g g ≤ 1) (c : Chime L) :
    Real.exp ((value (soft c g) f - value g f)/2 -
      (value g g - value (soft c g) (soft c g))/4) ≤
      1 + (value (soft c g) f - value g f)/2 :=
  exp_penalty (drift_sq hf g c) ((sub_le_self _ (value_pos _)).trans hg)

end Chime
end Mott
