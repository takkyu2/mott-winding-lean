module

public import Mott.MeshSize

/-! # The nontrivial change of weight under tilting costs at least two hops -/

@[expose] public section
noncomputable section
open Classical Finset Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {s r w h a : ℝ}

theorem strength_le (hw : w ≤ 1024) : strength ≤ rateRadius w :=
  div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem tilt_scale (L : ℕ) (c r : ℝ) (i : Axis) (a : ℝ) (x y : Site L) :
    tiltedRates L (c*r) i a x y = c * tiltedRates L r i a x y := by
  simp only [tiltedRates,traffic,Matrix.sum_apply,single_apply,mul_sum]
  exact sum_congr rfl fun e _ => by split <;> simp [mul_assoc]

omit [NeZero K] in
theorem tilt_grade (hL : 2 ≤ L) (c r h t a : ℝ) (i : Axis) (z : Film (Site L) K n m) :
    closedW (tiltedRates L (c*r) i a) h t z =
      c ^ (moving z).card * closedW (tiltedRates L r i a) h t z := by
  by_cases hz : Closed z
  · have hh (u) : ∀ x, tiltedRates L u i a x x = 0 := traffic_diag hL _
    rw [weight_grade (hh _) _ _ hz,weight_grade (hh _) _ _ hz,mul_left_comm]
    congr 1
    rw [← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun e _ => by rw [tilt_scale,mul_left_comm]
  have hh (u) : closedW (tiltedRates L u i a) h t z = 0 :=
    by_contra fun h => hz (closed_of_ne h)
  rw [hh,hh,mul_zero]

omit [NeZero K] in
theorem tilt_second (H : Thin L r w h) (i : Axis) (a : ℝ)
    (z : Film (Site L) K n m) (hz : 2 ≤ (moving z).card) :
    let t := w / ((n+1:ℕ):ℝ)
    closedW (tiltedRates L r i a) h t z ≤
      (r/strength)^2 * closedW (tiltedRates L strength i a) h t z := by
  have hs := tilt_grade (L := L) (by linarith [H.large]) (r/strength) strength h
    (w / ((n+1:ℕ):ℝ)) a i z
  rw [div_mul_cancel₀ _ strength_pos.ne'] at hs
  dsimp only
  rw [hs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one H.ratio.1 H.ratio.2 hz)
    (closedW_nonneg (tilted_nonneg strength_pos.le i a)
      (div_nonneg (by linarith [H.lower]) (by positivity)) z)

theorem tilt_change (hL : 2 ≤ L) (r h t a : ℝ) (i : Axis) (z : Film (Site L) K n m)
    (hz : ¬(L ≤ (support z).card ∧ 2 ≤ (moving z).card)) :
    closedW (tiltedRates L r i a) h t z = closedW (cubicRates L r) h t z := by
  rcases lt_or_ge (support z).card L with hlt | hge
  · exact tilt_small hL r h t a z i hlt
  by_cases hc : Closed z
  · have he : moving z = ∅ := card_eq_zero.mp (by
      have := no_single hc
      omega)
    have hd : ∀ x, tiltedRates L r i a x x = 0 := traffic_diag hL _
    have hd' : ∀ x, cubicRates L r x x = 0 := traffic_diag hL _
    rw [weight_grade hd _ _ hc, weight_grade hd' _ _ hc,he,prod_empty,prod_empty]
  have hh (B : Matrix (Site L) (Site L) ℝ) : closedW B h t z = 0 :=
    by_contra fun h => hc (closed_of_ne h)
  rw [hh,hh]

def changed (L K n m : ℕ) [NeZero K] :=
  ((particles L K n m).objects univ).filter (fun p =>
    L ≤ (support p).card ∧ 2 ≤ (moving p).card)

theorem change_sum (T : MeshSize s r w m) (hL : 3 ≤ L)
    (hh : |h| ≤ 1/8) (i : Axis) (ha : |a| ≤ 3) :
    (∑ p ∈ changed L K n m, closedW (tiltedRates L r i a) h (w / ((n+1:ℕ):ℝ)) p) ≤
      s / strength^2 * L^3 * Real.exp (-(L:ℝ)) := by
  let F := particles L K n m
  let t := w / ((n+1:ℕ):ℝ)
  let u := fun p : Film (Site L) K n m => closedW (tiltedRates L strength i a) h t p
  have hh' : |h| ≤ 3/8 := hh.trans (by norm_num)
  have hn : ∀ p, 0 ≤ u p := closedW_nonneg (tilted_nonneg strength_pos.le i a)
    (div_nonneg (by linarith [T.lower]) (by positivity))
  have ht := F.rare_large hn cylinder_card
    (tilt_light hL strength_pos.le (strength_le T.upper) T.lower hh' i ha) univ L
  have he : changed L K n m ⊆ (F.objects univ).filter (fun p => L ≤ (F.supp p).card) :=
    fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have hi := (sum_le_sum_of_subset_of_nonneg he (fun p _ _ => hn p)).trans ht
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,site_card,Nat.cast_mul,Nat.cast_pow] at hi
  calc
    _ ≤ ∑ p ∈ changed L K n m, (r/strength)^2 * u p :=
      sum_le_sum fun p hp => tilt_second (T.thin hL hh') i a p (mem_filter.mp hp).2.2
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_
      convert mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right T.layers.2
          (sq_nonneg strength)) (by positivity : 0 ≤ (L:ℝ)^3))
        (Real.exp_pos (-(L:ℝ))).le using 1
      ring

theorem tail_cut (hL : 48 * (s / strength^2) ≤ (L:ℝ)) :
    s / strength^2 * L^3 * Real.exp (-(L:ℝ)) ≤ 1/2 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he := Real.pow_div_factorial_le_exp L (by positivity) 4
  norm_num [Nat.factorial] at he
  linarith [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (L:ℝ)^3)]

end Mott.Wind
