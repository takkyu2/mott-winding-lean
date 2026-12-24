module

public import Winding.HopTail

/-! # Polynomial and exponentially small parts of a single-history bound -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C K b q : ℝ}

def baseCost (s : ℝ) := (2 * (hopRate s + 1))^2

def tailCost (s : ℝ) (L : ℕ) := 4 * Real.exp (-((hopRate s + 1)*L^3))

theorem baseCost_pos (ht : 0 < s) : 0 < baseCost s := by
  unfold baseCost hopRate
  positivity

theorem tailCost_pos (s : ℝ) (L : ℕ) : 0 < tailCost s L := by
  unfold tailCost
  positivity

theorem tiny_hop_tail {x : ℝ} (hn : 2*x ≤ n) :
    (n : ℝ)^2 ≤ 4 * Real.exp (-x) * (2*Real.exp 1)^n := by
  have h₁ : (n:ℝ)^2 ≤ 4 * Real.exp n := by
    have hl : (n:ℝ) / 2 ≤ Real.exp ((n:ℝ)/2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hp := pow_le_pow_left₀ (by positivity) hl 2
    rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ) * ((n:ℝ)/2) = n by push_cast; ring] at hp
    linarith only [hp]
  have h₂ : Real.exp x ≤ (2:ℝ)^n := by
    have hh : Real.exp (1/2) ≤ 2 := by
      have hp : Real.exp (1/2) * Real.exp (1/2) < 3 := by
        rw [← Real.exp_add,show (1:ℝ)/2+1/2 = 1 by ring]
        exact Real.exp_one_lt_three
      nlinarith
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hh n)
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith
  rw [mul_pow,← Real.exp_nat_mul,mul_one,Real.exp_neg]
  refine le_trans h₁ (le_trans ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)
      (show 0 ≤ 4 * (Real.exp x)⁻¹ by positivity)))
  apply le_of_eq
  field_simp

theorem split_hops (hl : 1 ≤ (L:ℝ)) (n : ℕ) :
    ((n:ℝ)/L)^2 ≤ baseCost s * L^4 + tailCost s L * (2 * Real.exp 1)^n := by
  have hp := zero_lt_one.trans_le hl
  have ht := tailCost_pos s L
  rcases le_total (n:ℝ) (2*((hopRate s + 1)*L^3)) with hn|hn
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hn hp.le) 2).trans_eq ?_
    rw [baseCost]; field_simp
  refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (by positivity)) ?_
  exact (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hl) 2).trans
    (tiny_hop_tail hn)

theorem tailCost_estimate (hl : 1 ≤ (L:ℝ)) (s : ℝ) :
    tailCost s L * Real.exp (hopRate s * L^3) ≤ 4 * Real.exp (-(L:ℝ)) := by
  rw [tailCost,mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have : (L:ℝ) ≤ (L:ℝ)^3 := le_self_pow₀ hl (by decide)
  linarith only [this]

end Mott.Wind
