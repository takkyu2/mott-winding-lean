module

public import Mott.StripBound
public import Mott.Tilt
public import Mott.Degree

/-! # A common rate bound for zero tilt and both signs of the winding probe -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Mott
variable {L : ℕ} {r a w : ℝ}

theorem ahead_ne (hL : 2 ≤ L) (x : Site L) (i : Axis) : ahead x i ≠ x := by
  intro e
  have he : finRotate L (x i) = x i := by simpa [ahead] using congrFun e i
  have h := rotate_lift (x i)
  rw [he] at h
  split at h <;> omega

theorem edge_ne (hL : 2 ≤ L) (e : Edge L) : src e ≠ dst e := by
  obtain ⟨x,i,_|_⟩ := e <;> simp [src, dst, ahead_ne hL, Ne.symm (ahead_ne hL x i)]

theorem traffic_nonneg {S E : Type} [DecidableEq S] [Fintype E]
    {u v : E → S} {k : E → ℝ} (hk : ∀ e, 0 ≤ k e) (x y : S) : 0 ≤ traffic u v k x y := by
  rw [traffic, Matrix.sum_apply]
  refine sum_nonneg fun e _ => ?_
  rw [single_apply]
  split
  · exact hk _
  · exact le_rfl

theorem traffic_diag (hL : 2 ≤ L) (k : Edge L → ℝ) (x : Site L) :
    traffic src dst k x x = 0 := by
  rw [traffic, Matrix.sum_apply]
  refine sum_eq_zero fun e _ => ?_
  rw [single_apply, ite_eq_right (fun he => edge_ne hL e (he.1.trans he.2.symm))]

theorem cubicRates_sum (hr : 0 ≤ r) (x : Site L) : ∑ y, cubicRates L r x y ≤ 6 * r := by
  simp only [cubicRates, traffic, Matrix.sum_apply, single_apply, ite_and]
  rw [sum_comm]
  simp only [← ite_sum_zero, sum_ite_eq, mem_univ, ite_true]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast src_six L x) hr

theorem tilted_zero (L : ℕ) (r : ℝ) (i : Axis) : tiltedRates L r i 0 = cubicRates L r := by
  simp [tiltedRates, cubicRates]

theorem tilted_nonneg (hr : 0 ≤ r) (i : Axis) (a : ℝ) (x y : Site L) :
    0 ≤ tiltedRates L r i a x y :=
  traffic_nonneg (fun _ => mul_nonneg hr (Real.exp_pos _).le) _ _

theorem tilted_le (hr : 0 ≤ r) (ha : |a| ≤ 3) (i : Axis) (x y : Site L) :
    tiltedRates L r i a x y ≤ Real.exp 3 * cubicRates L r x y := by
  simp only [tiltedRates, cubicRates, traffic, Matrix.sum_apply, single_apply, mul_sum]
  refine sum_le_sum fun e _ => ?_
  split
  · rw [mul_comm r]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hr
    obtain ⟨h1,h2⟩ := abs_le.mp ha
    simp only [step]
    split_ifs <;> push_cast <;> linarith
  · simp

def rateRadius (w : ℝ) := Real.exp (-(w/8) - 3) / 1536

theorem rateRadius_pos (w : ℝ) : 0 < rateRadius w := by unfold rateRadius; positivity

theorem tilted_dominated (L : ℕ) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w) (i : Axis)
    (ha : |a| ≤ 3) :
    Dominated (tiltedRates L r i a) (cubicRates L (1 / 1536)) w := by
  intro x y
  refine (tilted_le hr ha i x y).trans ?_
  simp only [cubicRates, traffic, Matrix.sum_apply, single_apply, mul_sum]
  refine sum_le_sum fun e _ => ?_
  split
  · refine (mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le).trans_eq ?_
    rw [rateRadius, ← mul_div_assoc, ← Real.exp_add,
      show 3 + (-(w/8) - 3) = -(w/8) by ring]
    ring
  · simp

theorem tilted_strip (hL : 2 ≤ L) {K n : ℕ} [NeZero K] {h t : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ rateRadius w) (i : Axis) (ha : |a| ≤ 3)
    (ht : 0 ≤ t) (hw : w = ((n+1:ℕ):ℝ) * t) (hw' : 512 ≤ w) (hh : |h| ≤ 3 / 8)
    (A : Finset (Site L)) :
    ∑ z : Tape (Site L) K n, (if active z = A then
        Real.exp (localPop A (input (z 0))) * (strip K n (tiltedRates L r i a) h t).wt z else 0) ≤
      Real.exp (-(w / 32) * A.card) := by
  apply strip_marked (tilted_dominated L hr hr' i ha) ht hw hw' hh (tilted_nonneg hr i a)
    (traffic_nonneg (fun _ => by norm_num)) (traffic_diag hL _)
  intro x
  exact (cubicRates_sum (by norm_num : (0:ℝ) ≤ 1 / 1536) x).trans (by norm_num)

end Mott
