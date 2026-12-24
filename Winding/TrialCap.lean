module

public import Winding.HoleWeight
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The infinitesimal weighted row inequality and its right neighbourhood -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter Matrix
namespace Mott.Wind.Economy
open scoped Topology Matrix.Norms.Operator
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T : ℕ} {q r h t : ℝ}
  {u v : Occ S p} {a b : S}


def speed (r : ℝ) := 2 * Real.exp 1 * r

def driftCap (L : ℕ) (r : ℝ) := 20000 * r^2 * ((L^3:ℕ):ℝ)

theorem energy_pos (u : States L) : 0 ≤ potential u := by
  rw [← diagonalEnergy_unit_filling 0]
  exact sum_nonneg fun x _ => atom_pos _

theorem speed_bound (hr : 0 < r) (hs : 512*r ≤ 1) {V P : ℝ} (hv : 0 ≤ V) (hp : 0 < P) :
    -V + speed r * (6*P*(512*r)+12*V+24*V/(512*r)) < 20000*r^2*P := by
  have he : speed r ≤ 6*r :=
    mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_three]) hr.le
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity)))
  have ht : 6*r * (24*V/(512*r)) = 9*V/32 := by field_simp; ring
  rw [mul_add,ht]
  linarith only [mul_le_mul_of_nonneg_right hs hv,hv,
    mul_pos (sq_pos_of_pos hr) hp]

theorem generator_bound (hL : 2 ≤ L) (hr : 0 < r) (hs : 512*r ≤ 1) (x : Named L) :
    ∑ y, drift (L^3) 0 (cubicRates L (speed r)) x y * trial (512*r) (occupation y) <
      driftCap L r * trial (512*r) (occupation x) := by
  have hp : 0 < ((L^3:ℕ):ℝ) := by
    have : 0 < L := by omega
    positivity
  have hq : 0 < 512*r := by positivity
  have hv := trial_pos hq (occupation x)
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right
    (speed_bound hr hs (energy_pos (occupation x)) hp) hv)
  rw [drift_cubic,labelledH,neg_sub,add_mul,mul_assoc (speed r)]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,diagonal_apply,
    sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [sub_eq_neg_add,neg_mul]
  apply add_le_add (le_refl _)
  simp only [mul_assoc,← mul_sum]
  simp only [sum_mul]
  rw [sum_comm,← mul_assoc 6]
  exact mul_le_mul_of_nonneg_left (cubic_moves hL hq hs x) (by unfold speed; positivity)

def Light (L : ℕ) (r t : ℝ) :=
  ∀ x : Named L,
    ∑ y, slice (L^3) 0 (cubicRates L (speed r)) (t/2) x y * trial (512*r) (occupation y) ≤
      Real.exp (t * driftCap L r / 2) * trial (512*r) (occupation x)

theorem light_right (hL : 2 ≤ L) (hr : 0 < r) (hs : 512*r ≤ 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Light L r t := by
  let B := cubicRates L (speed r)
  let f := slice (L^3) 0 B
  let W := fun x : Named L => trial (512*r) (occupation x)
  have hl : Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
        ((continuousAt_id (x := (0:ℝ))).div_const 2))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact half_pos (show 0 < t from ht)
  refine eventually_all.mpr fun x => ?_
  have ht := (slice_deriv (L^3) 0 B).tendsto_slope_zero_right
  have he (y : Named L) : Tendsto
      (fun t : ℝ => t⁻¹ * (f t x y - f 0 x y)) (𝓝[>] 0) (𝓝 (drift (L^3) 0 B x y)) := by
    simpa only [f,zero_add,smul_apply,smul_eq_mul,Matrix.sub_apply] using!
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht x) y
  have hd := tendsto_finsetSum univ (fun y _ => (he y).mul_const (W y))
  filter_upwards [(hd.comp hl).eventually (gt_mem_nhds (generator_bound hL hr hs x)),self_mem_nhdsWithin] with t ht' h₀
  change 0 < t at h₀
  simp only [Function.comp_apply,f,slice_zero,Matrix.one_apply,
    mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,W] at ht'
  rw [inv_mul_lt_iff₀ (by positivity)] at ht'
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (trial_pos
    (by positivity : 0 < 512*r) (occupation x)).le)
  linarith only [ht']

end Mott.Wind.Economy
