module

public import Winding.SelectEnergy
public import Winding.MeshLimit
public import Winding.Moments

/-! # Selecting a central event in the continuum self moment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {p L : ℕ} {r B ξ : ℝ}

def giantFlag (ξ : ℝ) (σ : Wiring p) := flag (giant ξ σ)

theorem giant_conjugate (τ σ : Wiring p) (h : giant ξ σ) :
    giant ξ (τ * σ * τ⁻¹) := by
  obtain ⟨C,hc,hh⟩ := h
  obtain ⟨a,_,rfl⟩ := mem_image.mp hc
  have he : (orbit σ a).image τ = orbit (τ * σ * τ⁻¹) (τ a) := by
    ext j
    obtain ⟨k,rfl⟩ := τ.surjective j
    simp [orbit,Perm.sameCycle_conj]
  refine ⟨_,mem_image_of_mem _ (mem_univ (τ a)),?_⟩
  rw [← he,card_image_of_injective _ τ.injective]
  exact hh

theorem giant_central (p : ℕ) (ξ : ℝ) : Central (giantFlag (p := p) ξ) := by
  intro τ σ
  apply congrArg flag
  apply propext
  refine ⟨fun h => ?_,giant_conjugate τ σ⟩
  simpa only [inv_inv,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using
    giant_conjugate τ⁻¹ _ h

theorem giant_self_bound {n : ℕ} (ξ : ℝ) (i : Axis) (h : History L n) :
    giantFlag ξ h.1 * selfTerm i h ≤ selfTerm i h := by
  unfold giantFlag flag
  split
  · rw [one_mul]
  rw [zero_mul]
  exact self_nn _ _

theorem class_integrable (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) (ξ : ℝ) :
    Integrable (L := L) r B (fun h => giantFlag ξ h.1 * selfTerm i h) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (integrable_self L hr hb i)
  · exact fun z => mul_nonneg (mass_nonneg hr hb _)
      (mul_nonneg (flag_nonneg _) (self_nn i _))
  intro z
  exact mul_le_mul_of_nonneg_left (giant_self_bound ξ i z.2) (mass_nonneg hr hb _)

theorem giant_self_le (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) (ξ : ℝ) :
    classI L (giantFlag ξ) r B i ≤ I L r B i := by
  refine hasSum_le (fun z => ?_) (class_integrable L hr hb i ξ).expectation
    (integrable_self L hr hb i).expectation
  exact mul_le_mul_of_nonneg_left (giant_self_bound ξ i z.2) (mass_nonneg hr hb _)

end Mott.Wind
