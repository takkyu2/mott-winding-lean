module

public import Mott.JumpCount
public import Mott.Charge

/-! # Homogeneous expansion in the hopping rate, with no bound on the degree -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} {z : Film S K n m}

open Matrix

def inputEnergy (h : ℝ) (z : Film S K n m) :=
  ∑ a : Stamp n m, ∑ x, atom h (input (atTime z a) x)

theorem local_weight_legs (B : Matrix S S ℝ) (h t : ℝ) (z : Film S K n m) :
    localWeight B h t z = Real.exp (-t * inputEnergy h z) *
      ∏ e : LegOf z, leg B t (fromSite e) (toSite e) := by
  simp only [inputEnergy,Fintype.sum_prod_type,mul_sum,Real.exp_sum,localWeight,drawWeight,
    rowWeight,prod_mul_distrib,Fintype.prod_sigma,Fintype.prod_prod_type]
  rfl

theorem weight_grade {B : Matrix S S ℝ} (hb : ∀ x, B x x = 0) (h t : ℝ) (hz : Closed z) :
    closedW B h t z = Real.exp (-t * inputEnergy h z) *
      ∏ e ∈ moving z, t * B (fromSite e) (toSite e) := by
  rw [closedW_eq hz,local_weight_legs,moving,prod_filter]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  by_cases he : toSite e = fromSite e
  · simp [he,leg,hb]
  simp [leg,he,Ne.symm he]

variable {L : ℕ}

theorem cubic_scale (L : ℕ) (a r : ℝ) (x y : Site L) :
    cubicRates L (a*r) x y = a * cubicRates L r x y := by
  simp only [cubicRates,traffic,Matrix.sum_apply,single_apply,mul_sum]
  exact sum_congr rfl fun e _ => by split <;> simp

theorem film_scale (hL : 2 ≤ L) (a r h t : ℝ) (z : Film (Site L) K n m) :
    closedW (cubicRates L (a*r)) h t z =
      a ^ (moving z).card * closedW (cubicRates L r) h t z := by
  by_cases hz : Closed z
  · have hh (s) : ∀ x, cubicRates L s x x = 0 := traffic_diag hL _
    rw [weight_grade (hh _) _ _ hz,weight_grade (hh _) _ _ hz,mul_left_comm]
    congr 1
    rw [← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun e _ => by rw [cubic_scale,mul_left_comm]
  have hh (s) : closedW (cubicRates L s) h t z = 0 :=
    by_contra fun h => hz (closed_of_ne h)
  rw [hh,hh,mul_zero]

theorem film_scaled_le (hL : 2 ≤ L) {R r t : ℝ} (hR : 0 < R)
    (hr : 0 ≤ r) (hr' : r ≤ R) (ht : 0 ≤ t) (h : ℝ)
    (z : Film (Site L) K n m) {k : ℕ} (hk : k ≤ (moving z).card) :
    closedW (cubicRates L r) h t z ≤
      (r / R) ^ k * closedW (cubicRates L R) h t z := by
  have hs := film_scale hL (r/R) R h t z
  rw [div_mul_cancel₀ _ hR.ne'] at hs
  rw [hs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hr' hR.le) hk)
    (closedW_nonneg (cubic_positive hR.le) ht z)

end Mott
