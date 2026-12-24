module

public import Mott.Cubic
public import Mott.Gibbs
public import Mott.Counting

/-! # One canonical ensemble for correlations and permutations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace

namespace Mott

variable {L : ℕ} {r β : ℝ}

theorem thermal_intertwines (L : ℕ) (r β : ℝ) :
    labelledThermal L r β * inclusion (Site L) (L ^ 3) =
      inclusion (Site L) (L ^ 3) * thermal L r β := by
  apply exp_intertwine
  rw [Matrix.smul_mul, Matrix.mul_smul, H_intertwines]

theorem partition_trace (L : ℕ) (r β : ℝ) :
    (∑ σ, insertedTrace (labelledThermal L r β) σ) / (Nat.factorial (L ^ 3) : ℝ) = Z L r β :=
  symmetric_trace (thermal_intertwines L r β)

theorem onebody_trace (r β : ℝ) (x y : Site L) :
    (∑ σ, insertedTrace (labelledThermal L r β * move (L ^ 3) y x) σ) /
      (Nat.factorial (L ^ 3) * Z L r β) = G r β x y := by
  rw [← div_div, G]
  congr 1
  apply symmetric_trace
  rw [Matrix.mul_assoc, move_intertwines, ← Matrix.mul_assoc, thermal_intertwines, Matrix.mul_assoc]

def offset (L : ℕ) (β : ℝ) : ℝ := β * ((L ^ 3 : ℕ) : ℝ) ^ 2

def stay (β : ℝ) (x : Named L) : ℝ := offset L β - β * potential (occupation x)

/-- Positive-series generator. A diagonal step keeps every label in place. -/
def generator (L : ℕ) (r β : ℝ) : Matrix (Named L) (Named L) ℝ :=
  diagonal (stay β) + (β * r) • ∑ e : Edge L, move (L ^ 3) (src e) (dst e)

theorem generator_eq (L : ℕ) (r β : ℝ) :
    generator L r β = -β • labelledH L r + offset L β • (1 : Matrix (Named L) (Named L) ℝ) := by
  unfold generator labelledH
  rw [smul_sub, smul_smul]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
    Matrix.one_apply, stay]
  split <;> ring

theorem exp_generator (L : ℕ) (r β : ℝ) :
    exp (generator L r β) = Real.exp (offset L β) • labelledThermal L r β := by
  rw [generator_eq, exp_shift, labelledThermal]

theorem stay_nonneg (hb : 0 ≤ β) (x : Named L) : 0 ≤ stay β x :=
  sub_nonneg.mpr (mul_le_mul_of_nonneg_left (potential_le _) hb)

theorem generator_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (x y : Named L) :
    0 ≤ generator L r β x y := by
  simp only [generator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, diagonal_apply]
  apply add_nonneg
  · split
    · exact stay_nonneg hb x
    · exact le_rfl
  · exact mul_nonneg (mul_nonneg hb hr) (sum_nonneg fun _ _ => move_nonneg _ _ _ _)

theorem labelled_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (x y : Named L) :
    0 ≤ labelledThermal L r β x y := by
  have h := exp_entry_nonneg (generator_nonneg hr hb) x y
  rw [exp_generator, Matrix.smul_apply, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)

theorem labelled_diag_pos (hr : 0 ≤ r) (hb : 0 ≤ β) (x : Named L) :
    0 < labelledThermal L r β x x := by
  have h := zero_lt_one.trans_le (exp_entry_diag (generator_nonneg hr hb) x)
  rw [exp_generator, Matrix.smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

theorem inserted_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (σ : Wiring (L ^ 3)) :
    0 ≤ insertedTrace (labelledThermal L r β) σ := by
  unfold insertedTrace
  exact sum_nonneg fun _ _ => labelled_nonneg hr hb _ _

theorem inserted_one_pos (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    0 < insertedTrace (labelledThermal L r β) 1 := by
  obtain ⟨x, _⟩ := occupation_surj (unitState L)
  unfold insertedTrace
  exact sum_pos' (fun _ _ => labelled_nonneg hr hb _ _)
    ⟨x, mem_univ _, labelled_diag_pos hr hb x⟩

theorem Z_pos (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ β) : 0 < Z L r β := by
  rw [← partition_trace]
  exact div_pos (sum_pos' (fun _ _ => inserted_nonneg hr hb _)
    ⟨1, mem_univ _, inserted_one_pos L hr hb⟩) (by positivity)

theorem prob_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (σ : Wiring (L ^ 3)) :
    0 ≤ prob L r β σ :=
  div_nonneg (inserted_nonneg hr hb σ) (mul_nonneg (Nat.cast_nonneg _) (Z_pos L hr hb).le)

theorem prob_total (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    ∑ σ, prob L r β σ = 1 := by
  simp only [prob, ← sum_div, ← div_div, partition_trace]
  exact div_self (Z_pos L hr hb).ne'

theorem cubic_tag (hL : 3 ≤ L) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    average (prob L r β) tag = 1 + (((L ^ 3 : ℕ) : ℝ) - 1) * P₂ L r β :=
  tag_pair _ (by exact le_trans (by decide : 2 ≤ 3 ^ 3) (Nat.pow_le_pow_left hL 3))
    _ (prob_total L hr hb)

theorem cubic_pair (hL : 3 ≤ L) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    (average (prob L r β) largest) ^ 2 ≤ P₂ L r β + 1 / ((L ^ 3 : ℕ) : ℝ) :=
  largest_pair _ (by exact le_trans (by decide : 2 ≤ 3 ^ 3) (Nat.pow_le_pow_left hL 3))
    _ (prob_nonneg hr hb) (prob_total L hr hb)

theorem beta_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 < beta s r := by
  unfold beta
  positivity

theorem beta_scale (s : ℝ) (hr : 0 < r) : 2 * beta s r * r ^ 2 = s := by
  unfold beta
  field_simp

end Mott
