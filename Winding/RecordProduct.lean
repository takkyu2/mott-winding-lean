module

public import Winding.RecordTrace

/-! # Product formula for arbitrary readings, with label closure -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator
namespace Mott.Wind.Recorder
variable (P : Recorder)
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} {r B t : ℝ}

variable {S : Type} [Fintype S] [DecidableEq S] {p : ℕ}

omit [Fintype S] in
theorem jet_one {δ : S → S → ℝ} (hδ : ∀ x, δ x x = 0) (C : Finset (Fin p)) :
    addJet P δ C 1 = 1 := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases he : x = y
  · subst y
    simp [addJet,Matrix.one_apply,raw,hδ,P.zero]
  simp [addJet,Matrix.one_apply,he]

omit [DecidableEq S] [Fintype S] in
theorem jet_smul (δ : S → S → ℝ) (C : Finset (Fin p)) (t : ℝ) (J : LabelKernel S p) :
    addJet P δ C (t • J) = t • addJet P δ C J := by
  ext x y
  simp only [addJet,Matrix.smul_apply,of_apply,smul_eq_mul,mul_assoc]

omit [DecidableEq S] [Fintype S] in
theorem jet_sum (δ : S → S → ℝ) (C : Finset (Fin p)) (J K : LabelKernel S p) :
    addJet P δ C (J+K) = addJet P δ C J + addJet P δ C K := by
  ext x y
  simp [addJet,add_mul]

theorem jet_deriv (δ : S → S → ℝ) (C : Finset (Fin p)) (h : ℝ) (A : Matrix S S ℝ) :
    HasDerivAt (fun t => addJet P δ C (slice p h A t)) (addJet P δ C (drift p h A)) 0 := by
  apply deriv_matrix
  intro x y
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp (slice_deriv p h A)
  have hu : HasDerivAt (fun t => slice p h A t x.1 y.1) (drift p h A x.1 y.1) 0 :=
    hasDerivAt_iff_tendsto_slope_zero.mpr
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht x.1) y.1)
  exact hu.mul_const (P.read (raw p δ C x.1 y.1) x.2 y.2)

theorem jet_limit [Nonempty S] {δ : S → S → ℝ} (hδ : ∀ x, δ x x = 0)
    (C : Finset (Fin p)) (h w : ℝ) (A : Matrix S S ℝ) :
    Tendsto (fun n : ℕ => addJet P δ C (slice p h A (w / n)) ^ n) atTop
      (𝓝 (exp (w • addJet P δ C (drift p h A)))) := by
  have hd : HasDerivAt (fun t : ℝ => addJet P δ C (slice p h A (t*w)))
      (w • addJet P δ C (drift p h A)) 0 := by
    have hd' : HasDerivAt (fun t => addJet P δ C (slice p h A t))
        (addJet P δ C (drift p h A)) (0 * w) := by
      rw [zero_mul]; exact jet_deriv P _ _ _ _
    simpa [Function.comp_def] using! hd'.scomp (0:ℝ) ((hasDerivAt_id' _).mul_const w)
  simpa only [one_div,inv_mul_eq_div] using! product_limit hd (by simp [jet_one P hδ])

def propagated (δ : S → S → ℝ) (p : ℕ) (h t : ℝ) (A : Matrix S S ℝ) : Family S p :=
  fun C => exp (t • addJet P δ C (drift p h A))

theorem meshed_limit [Nonempty S] {δ : S → S → ℝ} (hδ : ∀ x, δ x x = 0)
    (p m : ℕ) (h w : ℝ) (A : Matrix S S ℝ) :
    Tendsto (fun n : ℕ => meshed P p n m δ A h (w/((n+1:ℕ):ℝ))) atTop
      (𝓝 (propagated P δ p h (((m+1:ℕ):ℝ)*w) A)) := by
  refine tendsto_pi_nhds.mpr fun C => ?_
  have hm := (jet_limit P hδ C h w A).pow (m+1)
  rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at hm
  exact hm.comp (tendsto_add_atTop_nat 1)

omit [DecidableEq S] in
theorem continuous_measured (g : ℕ → ℝ) : Continuous (measured (p := p) (S := S) g) := by
  unfold measured
  refine (continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun C _ =>
    continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)).div_const _
  exact (continuous_apply C).matrix_elem _ _

end Mott.Wind.Recorder
