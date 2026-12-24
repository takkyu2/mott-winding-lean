module

public import Mott.Band
public import Mathlib.Algebra.Order.Chebyshev

/-! # Square-root scaling of an elementary one-dimensional dilution estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace Circle
variable [NeZero L] {p : ℝ} {f g : Fin L → ℝ}


open scoped Fin.NatCast

theorem arc_inj (x : Fin L) (h : m ≤ L) :
    Set.InjOn (fun j : ℕ => x + (j:Fin L)) ↑(range m) := by
  intro i hi j hj he
  have he' : (i:Fin L) = j := add_left_cancel he
  rw [Fin.natCast_eq_mk ((mem_range.mp hi).trans_le h),
    Fin.natCast_eq_mk ((mem_range.mp hj).trans_le h)] at he'
  exact congrArg (@Fin.val L) he'

theorem arc_cost (f : Fin L → ℝ) (x : Fin L) (h : m ≤ L) :
    (f (x + (m:Fin L)) - f x)^2 ≤ m * normSq (grad f) := by
  have he : ∑ i ∈ range m, grad f (x+(i:Fin L)) = f (x+(m:Fin L)) - f x := by
    simpa [grad,← add_assoc] using sum_range_sub (fun i : ℕ => f (x+(i:Fin L))) m
  rw [← he]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [card_range]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact sum_le_sum_of_injOn _ (arc_inj x h) (fun _ _ => mem_univ _)
    (fun _ _ => le_rfl) fun _ _ _ => sq_nonneg _

theorem Lazy.spread (hp : Lazy p) (hn : 0 < (n:ℝ)*(p/2)) {c : ℝ} (hc : 0 < c)
    (hf : m * normSq f ≤ n*(p/2)*(c/2)^2) (h₀ : ∀ x, 0 ≤ f x)
    (hm : 0 < m) (hL : m ≤ L) (h₁ : (∑ x, f x) ≤ m*c/2) (x : Fin L) :
    heat p n f x ≤ c := by
  let g := heat p n f
  have hh : (m:ℝ)*(g x - c/2) ≤ ∑ y, g y := by
    rw [← card_range m,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum_of_injOn _ (arc_inj x hL) (fun _ _ => mem_univ _) ?_
      (fun _ _ _ => hp.heat_nonneg h₀ n _)
    intro i hi
    have hi' := mem_range.mp hi
    have he : (g (x+(i:Fin L))-g x)^2 ≤ (c/2)^2 := by
      refine (arc_cost g x (hi'.le.trans hL)).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi'.le)
        (normSq_nonneg _)) ?_
      apply le_of_mul_le_mul_left _ hn
      rw [mul_left_comm]
      exact le_trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (normSq_nonneg _)).trans (hp.smooth n f)) (Nat.cast_nonneg _)) hf
    nlinarith
  unfold g at hh
  rw [heat_mass] at hh
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hm)
  linarith

theorem Lazy.band_spread (hp : Lazy p) (hk : 0 < k) (hL : 512*k ≤ L)
    (hn : 2^24 * (k:ℝ)^2 ≤ n*p) (x : Fin L) : heat p n (band L k) x ≤ 1/16 := by
  have hh : 0 < (n:ℝ)*(p/2) := by
    have ht : (0:ℝ) < 2^24 * (k:ℝ)^2 := by positivity
    linarith
  have hu : ∑ y, band L k y ≤ 8*(k:ℝ) := by
    refine (band_size _ _).trans ?_
    push_cast
    linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  refine hp.spread (f := band L k) hh (by norm_num) ?_ (fun _ => flag_nonneg _) (by positivity) hL ?_ x
  · rw [band_eq]
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
    push_cast
    linarith only [hn,sq_nonneg (k:ℝ)]
  push_cast
  linarith

end Circle
end Mott
