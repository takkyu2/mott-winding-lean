module

public import Mott.Paths
public import Mott.Winding

/-! # An open insertion in the same labelled Gibbs sum -/

@[expose] public section
noncomputable section
open Classical Matrix NormedSpace Finset

namespace Mott

variable {L n : ℕ} {r β : ℝ}

/-- The sole change to the trace is one unweighted hop b → a at the time cut. -/
def openMass (r β : ℝ) (a b : Site L) (h : History L n) : ℝ :=
  Real.exp (-offset L β) *
    ((n.factorial : ℝ)⁻¹ * weight r β h.2.1 h.2.2 *
      move (L ^ 3) b a (finish h.2.1 h.2.2) (h.2.1 ∘ h.1)) /
    (Nat.factorial (L ^ 3) * Z L r β)

theorem action_series (r β : ℝ) (x : Named L) (f : Named L → ℝ) :
    HasSum (fun n => ∑ w : Word L n,
      (n.factorial : ℝ)⁻¹ * weight r β x w * f (finish x w))
      (Real.exp (offset L β) * ∑ y, labelledThermal L r β x y * f y) := by
  have h (y : Named L) := (matrix_series_entry (generator L r β) x y).mul_right (f y)
  have hs := hasSum_sum (s := univ) (fun y _ => h y)
  simp only [exp_generator, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, word_action] at hs
  simpa only [mul_assoc, ← mul_sum] using hs

theorem open_series (r β : ℝ) (a b : Site L) :
    HasSum (fun n => ∑ h : History L n, openMass r β a b h) (G r β a b) := by
  rw [← onebody_trace, sum_div]
  simp only [History, Fintype.sum_prod_type]
  apply hasSum_sum
  intro σ _
  rw [insertedTrace, sum_div]
  apply hasSum_sum
  intro x _
  rw [Matrix.mul_apply]
  have h := ((action_series r β x (fun y => move (L ^ 3) b a y (x ∘ σ))).mul_left
    (Real.exp (-offset L β))).div_const (Nat.factorial (L ^ 3) * Z L r β)
  rw [← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  simpa only [openMass, ← sum_div, ← mul_sum] using h

theorem open_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (a b : Site L) (h : History L n) :
    0 ≤ openMass r β a b h := by
  have hv := weight_nonneg hr hb h.2.1 h.2.2
  have hz := Z_pos L hr hb
  unfold openMass
  have hm := move_nonneg b a (finish h.2.1 h.2.2) (h.2.1 ∘ h.1)
  positivity

theorem open_support (a b : Site L) (h : History L n) (hh : openMass r β a b h ≠ 0) :
    separation a b ≤ hops h.2.2 := by
  have hw : weight r β h.2.1 h.2.2 ≠ 0 := by
    intro e; exact hh (by simp [openMass, e])
  have hm : move (L ^ 3) b a (finish h.2.1 h.2.2) (h.2.1 ∘ h.1) ≠ 0 := by
    intro e; exact hh (by simp [openMass, e])
  simp only [move, of_apply] at hm
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hm
  split at hj
  · rename_i he
    exact insertion_requires_length a b h.2.1 h.2.2 h.1 j hw he.1 he.2
  · contradiction

theorem G_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (a b : Site L) : 0 ≤ G r β a b :=
  (open_series r β a b).nonneg (fun _ => sum_nonneg fun _ _ => open_nonneg hr hb _ _ _)

theorem trace_number (L : ℕ) :
    ∑ a : Site L, boson (L ^ 3) a a = ((L ^ 3 : ℕ) : ℝ) • (1 : Matrix (States L) (States L) ℝ) := by
  ext u v
  simp only [Matrix.sum_apply, boson_number, diagonal_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : u = v <;> simp [h, ← Nat.cast_sum, number_sum]

theorem G_trace (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    ∑ a : Site L, G r β a a = ((L ^ 3 : ℕ) : ℝ) := by
  simp only [G, ← sum_div, ← trace_sum, ← Matrix.mul_sum, trace_number, Matrix.mul_smul,
    Matrix.mul_one, trace_smul, smul_eq_mul]
  exact mul_div_cancel_right₀ _ (Z_pos L hr hb).ne'

/-- With zero hopping, the seam still sums over all permutations inside each site. -/
theorem zero_hop_kernel (L : ℕ) (β : ℝ) :
    labelledThermal L 0 β =
    diagonal fun x : Named L => Real.exp (-β * potential (occupation x)) := by
  unfold labelledThermal labelledH
  rw [zero_smul, sub_zero, ← diagonal_smul, exp_diagonal]
  congr 1
  ext x
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]

theorem zero_hop_trace (L : ℕ) (β : ℝ) (σ : Wiring (L ^ 3)) :
    insertedTrace (labelledThermal L 0 β) σ =
    ∑ x : Named L, if x = x ∘ σ then Real.exp (-β * potential (occupation x)) else 0 := by
  simp only [insertedTrace, zero_hop_kernel, diagonal_apply]

end Mott
