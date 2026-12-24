module

public import Winding.Direct

/-! # Bare Hamiltonian and the product of single-cycle characters -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C : ℝ}
open Matrix NormedSpace

theorem hamiltonian_scale (L : ℕ) (hu : 0 < U) (t : ℝ) :
    hamiltonian L U t = U • H L (t/U) := by
  rw [H,smul_sub,smul_smul,mul_div_cancel₀ _ hu.ne']
  rfl

theorem magnetic_scale (L : ℕ) (hu : 0 < U) (t : ℝ) (i : Axis) (φ : ℝ) :
    magnetic L U t i φ = U • twistedH L (t/U) i φ := by
  unfold twistedH
  have he (A : Matrix (States L) (States L) ℂ) :
      (↑(t/U) : ℂ) • A = (t/U) • A := by
    ext u v
    simp only [Matrix.smul_apply,smul_eq_mul]
    rfl
  rw [he,smul_sub,smul_smul,mul_div_cancel₀ _ hu.ne']
  rfl

theorem character_support (hl : 0 < L) (i : Axis) (φ : ℝ) (z : Sample L)
    (hz : density r B z ≠ 0) : character i φ z = phase φ (winding z.2.2.2 i) := by
  rw [phase,← total_quotient hl i z hz,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  rfl

theorem full_character (hl : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) (φ : ℝ) :
    HasSum (fun z : Sample L => (density r B z : ℂ) * character i φ z)
      (twistedZ L r B i φ / (Z L r B : ℂ)) := by
  have he : (fun z : Sample L => (density r B z : ℂ) * character i φ z) =
      fun z : Sample L => (density r B z : ℂ) * phase φ (winding z.2.2.2 i) := by
    funext z
    by_cases hz : density r B z = 0
    · simp [hz]
    rw [character_support hl i φ z hz]
  rw [he]
  refine (characteristic hl r B i φ).sigma_of_hasSum (fun _ => hasSum_fintype _) ?_
  refine Summable.of_norm_bounded (probability L hr hb).summable ?_
  intro z
  rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ density r B z from mass_nonneg hr hb _)]

theorem identification : Spec.Identification := by
  intro L hL U t β hu ht hb i
  have hl : 0 < L := hL
  have hr := div_nonneg ht hu.le
  have hb' := (mul_pos hb hu).le
  obtain ⟨z,_,_⟩ := seam_support hL hr hb' 1
  dsimp only
  rw [hamiltonian_scale L hu,smul_smul,neg_mul]
  refine ⟨site_card L,edge_card L,⟨unitState L⟩,⟨z⟩,rfl,rfl,Z_pos _ hr hb',?_,
    seam_expectation hr hb',fun φ => ?_⟩
  · rw [magnetic_scale L hu,smul_smul,neg_mul]
    change twistedZ L (t/U) (β*U) i 0 = (Z L (t/U) (β*U) : ℂ)
    rw [← Z_zero_twist hl hr hb' i, twistedZ_real]
  rw [magnetic_scale L hu,smul_smul,neg_mul]
  refine ⟨rfl,?_,twistedZ_pos _ _ _ _ _,twistedZ_real _ _ _ _ _,?_,full_character hl hr hb' i φ⟩
  · rw [IsHermitian,conjTranspose_smul,star_trivial,(twisted_hermitian L (t/U) i φ).eq]
  rw [free,trace_scale]
  rfl

end Mott.Wind
