module

public import Mott.Mesh
public import Mott.Winding

/-! # Real exponential tilt of the total displacement in the canonical law -/

@[expose] public section
noncomputable section

open Filter Matrix Finset NormedSpace
open scoped Topology
namespace Mott

variable {L n : ℕ} {r β : ℝ}

def tiltedRates (L : ℕ) (r : ℝ) (i : Axis) (a : ℝ) :=
  traffic (src (L := L)) dst fun e => r * Real.exp (a * step e i)

def tilted (L : ℕ) (r β : ℝ) (i : Axis) (a : ℝ) :=
  exp (β • drift (L ^ 3) 0 (tiltedRates L r i a))

def tiltRatio (L : ℕ) (r β : ℝ) (i : Axis) (a : ℝ) :=
  symTrace (tilted L r β i a) / Z L r β

theorem drift_tilt (L : ℕ) (h r : ℝ) (i : Axis) (a : ℝ) :
    drift (L ^ 3) h (tiltedRates L r i a) =
      -diagonal (fun x : Named L => potential (occupation x)) +
      r • ∑ e : Edge L, Real.exp (a * step e i) • move (L ^ 3) (src e) (dst e) := by
  have e : (fun x : Named L => diagonalEnergy h (occupation x)) =
      (fun x => potential (occupation x)) := funext fun _ => diagonalEnergy_unit_filling _ _
  rw [drift, e, tiltedRates, linearHop_traffic, Finset.smul_sum]
  simp only [mul_smul]

theorem mesh_tilt (hL : 0 < L) (M : ℕ) (r h w : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) (a : ℝ) :
    Tendsto (fun n => symTrace (mesh (L ^ 3) M n h w (tiltedRates L r i a)) /
      symTrace (cubicMesh L M n r h w)) atTop (𝓝 (tiltRatio L r (M * w) i a)) := by
  let : NeZero L := ⟨hL.ne'⟩
  have ht := mesh_limit (L ^ 3) M h w (tiltedRates L r i a)
  rw [drift_tilt, ← drift_tilt L 0] at ht
  exact (continuous_symTrace.continuousAt.tendsto.comp ht).div
    (mesh_partition hL M r h w) (Z_pos L hr (by positivity)).ne'

def tiltGen (L : ℕ) (r β : ℝ) (i : Axis) (a : ℝ) :=
  diagonal (fun x : Named L => stay β x) +
  (β * r) • ∑ e : Edge L, Real.exp (a * step e i) • move (L ^ 3) (src e) (dst e)

theorem tiltGen_exp (L : ℕ) (r β : ℝ) (i : Axis) (a : ℝ) :
    exp (tiltGen L r β i a) = Real.exp (offset L β) • tilted L r β i a := by
  rw [tilted, ← exp_shift, drift_tilt, smul_add, smul_smul]
  congr 1
  ext x y
  simp only [tiltGen, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply, diagonal_apply, stay, smul_eq_mul]
  split <;> ring

theorem tilt_one (r β : ℝ) (i : Axis) (a : ℝ) (x : Named L) (f : Named L → ℝ) :
    ∑ y, tiltGen L r β i a x y * f y =
      ∑ e : Event L, rate r β x e * Real.exp (a * increment e i) * f (advance x e) := by
  simp only [tiltGen, Matrix.add_apply, diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, add_mul, sum_add_distrib, mul_assoc, sum_mul, ← mul_sum, ite_mul, zero_mul]
  rw [sum_comm (f := fun y e => Real.exp (a * step e i) *
    (move (L ^ 3) (src e) (dst e) x y * f y)), Fintype.sum_option]
  simp_rw [← mul_sum, move_apply_sum]
  simp [rate, advance, increment, mul_sum, mul_add, mul_ite, ite_mul, Fintype.sum_prod_type,
    mul_assoc]

theorem tilt_power (r β : ℝ) (i : Axis) (a : ℝ) (x : Named L) (f : Named L → ℝ) (n : ℕ) :
    ∑ y, (tiltGen L r β i a ^ n) x y * f y =
      ∑ w : Word L n, weight r β x w * Real.exp (a * displacement w i) * f (finish x w) := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply, ite_mul, displacement]
  | succ n ih =>
    rw [pow_succ' (tiltGen L r β i a) n, sum_words]
    simp only [Matrix.mul_apply, sum_mul, mul_assoc, finish_cons, weight_cons,
      displacement_cons, Int.cast_add, mul_add, Real.exp_add]
    rw [sum_comm]
    simp_rw [← mul_sum, ih]
    rw [tilt_one]
    simp only [mul_sum]
    refine sum_congr rfl fun e _ => sum_congr rfl fun w _ => ?_
    ring

theorem tilt_entry (r β : ℝ) (i : Axis) (a : ℝ) (x y : Named L) (n : ℕ) :
    (tiltGen L r β i a ^ n) x y =
      ∑ w : Word L n, if finish x w = y then
        weight r β x w * Real.exp (a * displacement w i) else 0 := by
  simpa [mul_ite] using (tilt_power r β i a x (fun z => if z = y then 1 else 0) n)

theorem displacement_mgf (L : ℕ) (r β : ℝ) (i : Axis) (a : ℝ) :
    HasSum (fun n => ∑ h : History L n, mass r β h * Real.exp (a * displacement h.2.2 i))
      (tiltRatio L r β i a) := by
  simp only [tiltRatio, symTrace, History, Fintype.sum_prod_type, div_div, sum_div,
    insertedTrace]
  apply hasSum_sum
  intro σ _
  apply hasSum_sum
  intro x _
  have h := ((matrix_series_entry (tiltGen L r β i a) x (x ∘ σ)).mul_left
    (Real.exp (-(offset L β)))).div_const (Nat.factorial (L ^ 3) * Z L r β)
  rw [tiltGen_exp, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul] at h
  refine h.congr_fun fun n => ?_
  simp only [tilt_entry, smul_eq_mul, mul_sum, sum_div]
  refine sum_congr rfl fun w _ => ?_
  simp only [mass, raw]
  split <;> ring

end Mott
