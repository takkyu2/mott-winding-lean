module

public import Mott.Atomic
public import Mott.LayerHops
public import Mott.RowBound

/-! # Fixed-width local propagation with no local occupation cutoff
The edge type can describe any directed induced graph, including an empty one. -/

@[expose] public section
noncomputable section

open Finset Matrix NormedSpace
namespace Mott

variable {S E : Type} [Fintype S] [DecidableEq S] [Fintype E] {p : ℕ}

def layerGen (p : ℕ) (a b : E → S) (q h w : ℝ) : Matrix (Occ S p) (Occ S p) ℝ :=
  w • (q • layerHops p a b - diagonal (diagonalEnergy h))

def layer (p : ℕ) (a b : E → S) (q h w : ℝ) : Matrix (Occ S p) (Occ S p) ℝ :=
  exp (layerGen p a b q h w)

/-- Constant chemical shift drops out on the entire unit-filled torus. -/
theorem layer_eq (L : ℕ) (q h w : ℝ) :
    layer (L^3) (src (L := L)) dst q h w = thermal L q w := by
  have e : (diagonalEnergy h : States L → ℝ) = potential :=
    funext (diagonalEnergy_unit_filling h)
  rw [layer, layerGen, e, thermal, H, layerHops, neg_smul, ← smul_neg, neg_sub]

variable {a b : E → S} {q h w : ℝ}

theorem layer_rows (ha : Six a) (hb : Six b) (hq : 0 ≤ q) (hq' : q ≤ 1 / 192)
    (hh : |h| ≤ 3 / 8) (hw : 0 ≤ w) :
    (∀ u v, 0 ≤ layer p a b q h w u v) ∧
    (∀ u, ∑ v, layer p a b q h w u v ≤
      Real.exp (w * ((Fintype.card S : ℝ) - p / 16))) := by
  apply rows_exp
  · intro u v huv
    simp only [layerGen, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      diagonal_apply_ne _ huv, sub_zero]
    exact mul_nonneg hw (mul_nonneg hq (layerHops_nonneg _ _ _ _))
  · intro u
    simp only [layerGen, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← mul_sum,
      sum_sub_distrib, diagonal_apply, sum_ite_eq, mem_univ, ite_true]
    apply mul_le_mul_of_nonneg_left _ hw
    have h1 := mul_le_mul hq' (layerHops_row ha hb u)
      (sum_nonneg fun _ _ => layerHops_nonneg _ _ _ _) (by norm_num)
    linarith [diagonalEnergy_lower h hh u, Nat.cast_nonneg (α := ℝ) (Fintype.card S)]

theorem layer_open_rows (ha : Six a) (hb : Six b) (hq : 0 ≤ q) (hq' : q ≤ 1 / 192)
    (hh : |h| ≤ 3 / 8) (hw : 0 ≤ w) (x y : S) (u : Occ S p) :
    ∑ v, (layer p a b q h w * boson p x y) u v ≤
      Real.exp (w * ((Fintype.card S : ℝ) - p / 16)) * (2 * p + 1) :=
  rows_mul (layer_rows ha hb hq hq' hh hw).1 (layer_rows ha hb hq hq' hh hw).2
    (insertion_row x y) (by positivity) u

theorem layer_majorant (k p : ℕ) (hw : 128 ≤ w) :
    Real.exp (w * ((k : ℝ) - p / 16)) * (2 * p + 1) ≤
      (Real.exp w) ^ k * ((1:ℝ) / 2) ^ p * ((1:ℝ) / 2) ^ p := by
  have hp : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have he : Real.exp (-4) ≤ ((1:ℝ) / 2) * (1 / 2) := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 4)]
    linarith [Real.add_one_le_exp 4]
  calc
    _ ≤ Real.exp (w * ((k : ℝ) - p / 16)) * Real.exp (2 * p) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ ≤ Real.exp ((k : ℝ) * w + p * (-4)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    _ = (Real.exp w) ^ k * Real.exp (-4) ^ p := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    _ ≤ _ := by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le he _) (by positivity)

omit [DecidableEq S] in
theorem sector_bound {K : Matrix (Occ S p) (Occ S p) ℝ} (hw : 128 ≤ w)
    (hr : ∀ u, ∑ v, K u v ≤ Real.exp (w * ((Fintype.card S : ℝ) - p / 16)) * (2 * p + 1)) :
    ∑ u, ∑ v, K u v ≤ (2 * Real.exp w) ^ Fintype.card S * ((1:ℝ) / 2) ^ p := by
  calc
    _ ≤ ∑ _ : Occ S p, (Real.exp w) ^ Fintype.card S * ((1:ℝ) / 2) ^ p * (1 / 2) ^ p :=
      sum_le_sum fun u _ => (hr u).trans (layer_majorant _ _ hw)
    _ = (Fintype.card (Occ S p) * ((1:ℝ) / 2) ^ p) *
         ((Real.exp w) ^ Fintype.card S * (1 / 2) ^ p) := by
      rw [sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ 2 ^ Fintype.card S * ((Real.exp w) ^ Fintype.card S * (1 / 2) ^ p) :=
      mul_le_mul_of_nonneg_right (occ_card_geom S p) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem layer_sector (ha : Six a) (hb : Six b) (hq : 0 ≤ q) (hq' : q ≤ 1 / 192)
    (hh : |h| ≤ 3 / 8) (hw : 128 ≤ w) (p : ℕ) :
    ∑ u, ∑ v, layer p a b q h w u v ≤ (2 * Real.exp w) ^ Fintype.card S * ((1:ℝ) / 2) ^ p := by
  apply sector_bound hw
  intro u
  refine ((layer_rows ha hb hq hq' hh (by linarith : 0 ≤ w)).2 u).trans ?_
  exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith [Nat.cast_nonneg (α := ℝ) p])

theorem layer_open_sector (ha : Six a) (hb : Six b) (hq : 0 ≤ q) (hq' : q ≤ 1 / 192)
    (hh : |h| ≤ 3 / 8) (hw : 128 ≤ w) (p : ℕ) (x y : S) :
    ∑ u, ∑ v, (layer p a b q h w * boson p x y) u v ≤
      (2 * Real.exp w) ^ Fintype.card S * ((1:ℝ) / 2) ^ p :=
  sector_bound hw (layer_open_rows ha hb hq hq' hh (by linarith) x y)

end Mott
