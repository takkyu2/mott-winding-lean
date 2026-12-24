module

public import Mott.Hops

/-! # Normalized permutation trace on the canonical symmetric sector -/

@[expose] public section
noncomputable section

open Classical Finset Equiv Matrix

namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {N : ℕ}

theorem inclusion_orthonormal (S : Type) [Fintype S] [DecidableEq S] (N : ℕ) :
    (inclusion S N)ᵀ * inclusion S N = 1 := by
  ext u v
  rw [mul_inclusion, Matrix.one_apply]
  have h (y : Config S N) (hy : y ∈ labels v) :
      (inclusion S N)ᵀ u y = if v = u then (Real.sqrt (labels u).card)⁻¹ else 0 := by
    simp only [transpose_apply, inclusion, of_apply, mem_labels.mp hy]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  by_cases e : v = u
  · subst v
    have hp := labels_real_pos u
    simp only [↓reduceIte, mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  · simp [e, Ne.symm e]

/-- Projector averaging a labelled state over all N! label permutations. -/
def symmetrizer (S : Type) [DecidableEq S] (N : ℕ) :
    Matrix (Config S N) (Config S N) ℝ :=
  .of fun x y => (Fintype.card (Seam x y) : ℝ) / N.factorial

theorem projection_is_average (S : Type) [Fintype S] [DecidableEq S] (N : ℕ) :
    inclusion S N * (inclusion S N)ᵀ = symmetrizer S N := by
  ext x y
  have h : (inclusion S N * (inclusion S N)ᵀ) x y =
      (Real.sqrt (labels (occupation x)).card)⁻¹ * inclusion S N y (occupation x) := by
    simp [inclusion, Matrix.mul_apply, ite_mul]
    by_cases e : occupation x = occupation y <;> simp [e, Ne.symm]
  rw [h, inclusion, of_apply, symmetrizer, of_apply, seam_count]
  by_cases e : occupation x = occupation y
  · rw [ite_eq_left e.symm, ite_eq_left e, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have k := labels_real_pos (occupation x)
    rw [← labels_count (occupation x), Nat.cast_mul]
    have hk : (0 : ℝ) < seamFactor (occupation x) := by exact_mod_cast seamFactor_pos _
    field_simp
  · simp [e, Ne.symm e]

/-- A trace closed by the permutation σ. Configurations may coincide at the cut. -/
def insertedTrace {S : Type} [Fintype S] {N : ℕ}
    (K : Matrix (Config S N) (Config S N) ℝ) (σ : Wiring N) : ℝ :=
  ∑ x, K x (x ∘ σ)

theorem inserted_sum (K : Matrix (Config S N) (Config S N) ℝ) :
    (∑ σ, insertedTrace K σ) / N.factorial = trace (symmetrizer S N * Kᵀ) := by
  simp only [insertedTrace, trace, diag_apply, Matrix.mul_apply, symmetrizer, of_apply, transpose_apply]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [seam_sum x (K x), mul_sum, labels, sum_filter, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [seam_count]
  by_cases e : occupation x = occupation y
  · simp only [e, ↓reduceIte]
    ring
  · simp [e, Ne.symm e]

theorem symmetric_trace {K : Matrix (Config S N) (Config S N) ℝ}
    {A : Matrix (Occ S N) (Occ S N) ℝ}
    (h : K * inclusion S N = inclusion S N * A) :
    (∑ σ, insertedTrace K σ) / N.factorial = trace A := by
  rw [inserted_sum, ← projection_is_average, ← trace_transpose, transpose_mul, transpose_transpose,
    transpose_mul, transpose_transpose, ← Matrix.mul_assoc, h, trace_mul_cycle, inclusion_orthonormal,
    Matrix.one_mul]

theorem identity_trace (S : Type) [Fintype S] [DecidableEq S] (N : ℕ) :
    (∑ σ : Wiring N, insertedTrace (1 : Matrix (Config S N) (Config S N) ℝ) σ) /
      N.factorial = Fintype.card (Occ S N) := by
  rw [symmetric_trace (A := 1) (by simp), trace_one]

end Mott
