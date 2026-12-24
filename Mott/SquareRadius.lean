module

public import Mott.Diffusion

/-! # Second moment on the discrete circle including both kinds of antipodes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace Circle
variable [NeZero L] {p : ℝ} {f g : Fin L → ℝ}


def radius (x : Fin L) : ℝ := ringSep 0 x

theorem nearby (x : Fin L) :
    ringSep 0 (x+1) ≤ ringSep 0 x + 1 ∧ ringSep 0 (x-1) ≤ ringSep 0 x + 1 := by
  have h₁ := (ringSep_step 0 x).2
  have h₂ := (ringSep_step 0 (x-1)).1
  simpa only [finRotate_apply,sub_add_cancel] using And.intro h₁ h₂

theorem nearer (x : Fin L) (hx : ringSep 0 x ≠ 0) :
    ringSep 0 (x+1) + 1 ≤ ringSep 0 x ∨ ringSep 0 (x-1) + 1 ≤ ringSep 0 x := by
  have h₁ := rotate_lift x
  have h₂ := rotate_lift (x-1)
  simp only [finRotate_apply,sub_add_cancel] at h₁ h₂
  simp only [ringSep,Nat.dist,Fin.val_zero] at hx ⊢
  split at h₁ <;> split at h₂ <;> omega

theorem radius_step (x : Fin L) :
    radius (x+1)^2 + radius (x-1)^2 ≤ 2*radius x^2 + 2 := by
  have h₁ : radius (x+1) ≤ radius x + 1 := by unfold radius; exact_mod_cast (nearby x).1
  have h₂ : radius (x-1) ≤ radius x + 1 := by unfold radius; exact_mod_cast (nearby x).2
  have h₃ : 0 ≤ radius (x+1) := Nat.cast_nonneg _
  have h₄ : 0 ≤ radius (x-1) := Nat.cast_nonneg _
  have h₅ := pow_le_pow_left₀ h₃ h₁ 2
  have h₆ := pow_le_pow_left₀ h₄ h₂ 2
  by_cases hx : ringSep 0 x = 0
  · have hz : radius x = 0 := by simp [radius,hx]
    rw [hz] at h₅ h₆ ⊢; linarith
  rcases nearer x hx with h|h
  · have he : radius (x+1) + 1 ≤ radius x := by unfold radius; exact_mod_cast h
    linarith only [h₆,pow_le_pow_left₀ h₃ (le_sub_iff_add_le.mpr he) 2]
  have he : radius (x-1) + 1 ≤ radius x := by unfold radius; exact_mod_cast h
  linarith only [h₅,pow_le_pow_left₀ h₄ (le_sub_iff_add_le.mpr he) 2]

theorem Lazy.second (hp : Lazy p) (n : ℕ) (x : Fin L) :
    heat p n (fun y => radius y^2) x ≤ radius x^2 + 2*n*p := by
  induction n generalizing x with
  | zero => simp [heat]
  | succ n ih =>
    rw [heat,step,Nat.cast_succ]
    have h : 0 ≤ 1-2*p := by linarith [hp.small]
    linarith only [mul_le_mul_of_nonneg_left (ih x) h,
      mul_le_mul_of_nonneg_left (add_le_add (ih (x+1)) (ih (x-1))) hp.nonneg,
      mul_le_mul_of_nonneg_left (radius_step x) hp.nonneg]

end Circle
end Mott
