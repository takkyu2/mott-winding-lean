module

public import Winding.Statement
public import Winding.Moments
public import Mott.Model
public import Mott.OneBody
public import Mott.Target

/-! # Physical inverse temperature and the actual two-sided twist curvature -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace Filter
open scoped Topology
namespace Mott.Wind

variable {L : ℕ} {U r β s : ℝ}

theorem trace_scale (L : ℕ) (U r β : ℝ) (i : Axis) (φ : ℝ) :
    traceφ L U r β i φ = twistedZ L r (β * U) i φ := by
  unfold traceφ twistedZ
  rw [smul_smul, neg_mul]

theorem free_scale (L : ℕ) (hU : 0 < U) (r : ℝ) (hb : 0 < β) (i : Axis) :
    free L U r β i = fun φ => U * freeEnergy L r (β * U) i φ := by
  ext φ
  rw [free, trace_scale, freeEnergy]
  field_simp

theorem response (hl : 0 < L) (hU : 0 < U) (hr : 0 ≤ r) (hb : 0 < β) (i : Axis) :
    HasDerivAt (free L U r β i) 0 0 ∧
    HasDerivAt (deriv (free L U r β i)) (W₂ L r (β * U) i / β) 0 := by
  have hB := mul_pos hb hU
  have hL : 0 < L := hl
  have hd : HasDerivAt (freeEnergy L r (β * U) i) 0 0 := by
    simpa only [sine_zero, mul_zero, zero_div, neg_zero] using
      free_deriv hL hr hB.le i 0 (twistedZ_pos L r (β * U) i 0).ne'
  rw [free_scale L hU r hb, deriv_const_mul_field']
  have he : W₂ L r (β * U) i / β = U * (W₂ L r (β * U) i / (β * U)) := by field_simp
  rw [he]
  exact ⟨by simpa only [mul_zero] using hd.const_mul U, (free_curvature hL hr hB.le i).const_mul U⟩

theorem helicity_scale (hl : 0 < L) (hU : 0 < U) (hr : 0 ≤ r) (hb : 0 < β) (i : Axis) :
    helicity L U r β i = U * stiffness L r (β * U) i := by
  rw [helicity, (response hl hU hr hb i).2.deriv, stiffness]
  field_simp

theorem finite_volume (hl : 0 < L) (hU : 0 < U) (hr : 0 ≤ r) (hb : 0 < β) (i : Axis) :
    FiniteVolume L U r β i := by
  have hB := mul_pos hb hU
  have hL : 0 < (L : ℝ) := by exact_mod_cast hl
  have hd := response hl hU hr hb i
  refine ⟨Z_pos L hr hB.le, pile _, fun z => mass_nonneg hr hB.le z.2,
    probability L hr hB.le, mass_marginal L r (β * U), fun _ h hh =>
    ⟨cycle_lift h hh i, turn_sum _ _ _, total_variation _ _ _⟩,
    (integrable_self L hr hB.le i).expectation, (integrable_cross L hr hB.le i).expectation,
    fun φ => ?_, hd.1, hd.2, split L hr hB.le i, ?_, helicity_scale hl hU hr hb i⟩
  · rw [trace_scale]
    exact ⟨twistedZ_pos L r (β * U) i φ, twistedZ_real L r (β * U) i φ,
      characteristic hl r (β * U) i φ⟩
  · rw [helicity, hd.2.deriv]
    field_simp

theorem units (hU : 0 < U) (hr : 0 < r) (hs : 0 < s) :
    let β := inverseTemperature U s r
    let t := U * r
    0 < β ∧ t / U = r ∧ 2 * β * t ^ 2 / U = s ∧ β * U = beta s r := by
  dsimp only [inverseTemperature, beta]
  exact ⟨by positivity, by field_simp, by field_simp, by field_simp⟩

theorem coexist_of_old (hU : 0 < U) (hr : 0 < r) (hs : 0 < s)
    (old : AtParameters s r) : Coexist U s r := by
  let β := inverseTemperature U s r
  obtain ⟨hb,ht,he,hB⟩ := units hU hr hs
  dsimp only [AtParameters] at old
  rw [← hB] at old
  obtain ⟨_,hd,hp⟩ := old
  obtain ⟨hg,hn⟩ := ChargeAt.uniform hd
  obtain ⟨C,c,hC,hc,hl⟩ := hd
  refine ⟨hb,ht,he,hB, fun _ h i => finite_volume (by omega) hU hr.le hb i, hp, hg, hn,
    max 1 U * C, c, by positivity, hc, fun L hL => ?_⟩
  obtain ⟨_, hx, hi⟩ := hl L hL
  refine ⟨fun x y => (hx x y).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hC.le (le_max_left _ _)) (Real.exp_pos _).le), fun i => ?_⟩
  rw [helicity_scale (by omega) hU hr.le hb, mul_assoc (max _ _)]
  exact ⟨mul_nonneg hU.le (hi i).1, mul_le_mul (le_max_right _ _) (hi i).2.1 (hi i).1
    (hU.le.trans (le_max_right _ _))⟩

end Mott.Wind
