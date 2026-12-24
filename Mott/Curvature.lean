module

public import Mott.Moments
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The equilibrium twist curvature in units U = 1 -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology

namespace Mott

variable {L : ℕ} {r β : ℝ}

def freeEnergy (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) : ℝ :=
  -Real.log (twistedZ L r β i φ).re / β

def stiffness (L : ℕ) (r β : ℝ) (i : Axis) : ℝ :=
  (L : ℝ) ^ 2 * W₂ L r β i / (β * (L : ℝ) ^ 3)

def cosineBlock (L : ℕ) (r β : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ h : History L n, mass r β h * Real.cos (φ * winding h.2.2 i)

def sineBlock (L : ℕ) (r β : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ h : History L n, mass r β h * (-(Real.sin (φ * winding h.2.2 i)) * winding h.2.2 i)

def secondBlock (L : ℕ) (r β : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ h : History L n, mass r β h *
    (-Real.cos (φ * winding h.2.2 i) * (winding h.2.2 i : ℝ) ^ 2)

def sineSeries (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) : ℝ := ∑' n, sineBlock L r β i n φ

theorem cosine_deriv (L : ℕ) (r β : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) :
    HasDerivAt (cosineBlock L r β i n) (sineBlock L r β i n φ) φ := by
  unfold cosineBlock sineBlock
  apply HasDerivAt.fun_sum
  intro h _
  simpa using (((hasDerivAt_id' φ).mul_const (winding h.2.2 i : ℝ)).cos.const_mul (mass r β h))

theorem sine_deriv (L : ℕ) (r β : ℝ) (i : Axis) (n : ℕ) (φ : ℝ) :
    HasDerivAt (sineBlock L r β i n) (secondBlock L r β i n φ) φ := by
  unfold sineBlock secondBlock
  apply HasDerivAt.fun_sum
  intro h _
  let w := (winding h.2.2 i : ℝ)
  simpa [w, sq, mul_assoc] using
    ((((hasDerivAt_id' φ).mul_const w).sin.neg.mul_const w).const_mul (mass r β h))

theorem sine_bound (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β)
    (i : Axis) (n : ℕ) (φ : ℝ) :
    ‖sineBlock L r β i n φ‖ ≤ majorant L r β n := by
  apply weighted_bound hL hr hb i (fun x => -Real.sin (φ * x) * x) _ n
  intro x
  rw [abs_mul, abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (le_max_left _ _)

theorem second_bound (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β)
    (i : Axis) (n : ℕ) (φ : ℝ) :
    ‖secondBlock L r β i n φ‖ ≤ majorant L r β n := by
  apply weighted_bound hL hr hb i (fun x => -Real.cos (φ * x) * x ^ 2) _ n
  intro x
  rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg x)]
  exact (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)).trans (le_max_right _ _)

theorem sine_zero (L : ℕ) (r β : ℝ) (i : Axis) : sineSeries L r β i 0 = 0 := by
  simp [sineSeries, sineBlock]

theorem sineSeries_deriv_zero (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) :
    HasDerivAt (sineSeries L r β i) (-W₂ L r β i) 0 := by
  have h0 : Summable fun n => sineBlock L r β i n 0 := by
    simp [sineBlock]
  have hd := hasDerivAt_tsum (g := sineBlock L r β i) (g' := secondBlock L r β i)
    (majorant_summable L r β) (sine_deriv L r β i) (second_bound hL hr hb i) h0 0
  simpa [secondBlock, W₂, sineSeries, ← tsum_neg, ← sum_neg_distrib] using! hd

theorem Z_zero_twist (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) :
    (twistedZ L r β i 0).re = Z L r β := by
  have h := cos_characteristic hL r β i 0
  simp only [zero_mul, Real.cos_zero, mul_one] at h
  exact (div_eq_one_iff_eq (Z_pos L hr hb).ne').mp (h.unique (mass_total L hr hb))

theorem Z_deriv (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) (φ : ℝ) :
    HasDerivAt (fun t => (twistedZ L r β i t).re) (Z L r β * sineSeries L r β i φ) φ := by
  have h0 : Summable fun n => cosineBlock L r β i n 0 := (cos_characteristic hL r β i 0).summable
  have hd := hasDerivAt_tsum (g := cosineBlock L r β i) (g' := sineBlock L r β i)
    (majorant_summable L r β) (cosine_deriv L r β i) (sine_bound hL hr hb i) h0 φ
  apply (hd.const_mul (Z L r β)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change _ = Z L r β * ∑' n, cosineBlock L r β i n t
    unfold cosineBlock
    rw [(cos_characteristic hL r β i t).tsum_eq, mul_div_cancel₀ _ (Z_pos L hr hb).ne']

theorem free_deriv (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) (φ : ℝ)
    (hφ : (twistedZ L r β i φ).re ≠ 0) :
    HasDerivAt (freeEnergy L r β i)
      (-(Z L r β * sineSeries L r β i φ / (twistedZ L r β i φ).re) / β) φ :=
  ((Z_deriv hL hr hb i φ).log hφ).neg.div_const _

/-- The second derivative exists in the ordinary two-sided sense. -/
theorem free_curvature (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) :
    HasDerivAt (deriv (freeEnergy L r β i)) (W₂ L r β i / β) 0 := by
  have hz : (twistedZ L r β i 0).re ≠ 0 := by
    rw [Z_zero_twist hL hr hb]
    exact (Z_pos L hr hb).ne'
  have hd := Z_deriv hL hr hb i 0
  have he := (((sineSeries_deriv_zero hL hr hb i).const_mul (Z L r β)).fun_div hd hz).neg.div_const β
  have ha : deriv (freeEnergy L r β i) =ᶠ[𝓝 (0 : ℝ)] fun φ =>
      -(Z L r β * sineSeries L r β i φ / (twistedZ L r β i φ).re) / β := by
    filter_upwards [hd.continuousAt.eventually_ne hz] with φ hφ
    exact (free_deriv hL hr hb i φ hφ).deriv
  have h := he.congr_of_eventuallyEq ha
  rw [sine_zero, Z_zero_twist hL hr hb] at h
  convert h using 1
  have hp := Z_pos L hr hb
  field_simp
  ring

theorem stiffness_curvature (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) :
    stiffness L r β i =
      (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3 := by
  rw [stiffness, (free_curvature hL hr hb i).deriv, ← mul_div_assoc, div_div]

theorem stiffness_nonneg (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ β) (i : Axis) :
    0 ≤ stiffness L r β i :=
  div_nonneg (mul_nonneg (sq_nonneg _) (W₂_nonneg L hr hb i)) (by positivity)

end Mott
