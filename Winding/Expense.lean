module

public import Winding.FineChoice

/-! # Scalar costs of extra samples and of one overlap -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

open Filter Schedule
set_option exponentiation.threshold 200000

namespace ScaleChoice
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}

variable {Y Z : ℕ}

theorem loss_pos (h : 0 < Y) : 0 < allowance Y := by
  unfold allowance attempts
  positivity

theorem power_exact (h : 0 < Y) : 16*((attempts Y:ℝ)*allowance Y) = 1 := by
  unfold allowance attempts
  field_simp

theorem attempt_volume (h : 0 < Y) : (attempts Y:ℝ)*((precision Y)^5)^2 = (Y:ℝ)^2 := by
  unfold attempts precision
  rw [Nat.cast_pow]
  field_simp


theorem economical (hy : 16777216*(B+1) ≤ Y) (hz : Y^16 ≤ Z) :
    ((B:ℝ)+1) * (512*target Z) ≤ allowance Y ∧
    ((B:ℝ)+1) * precision Z ≤ 2*allowance Y*(1/8) := by
  have hi : 0 < Y := by omega
  have hj : 0 < Z := (pow_pos hi 16).trans_le hz
  have hh : 16777216*(B+1)*Y^12 ≤ Z := calc
    _ ≤ Y*Y^12 := Nat.mul_le_mul_right _ hy
    _ = Y^13 := (pow_succ' _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right hi (by decide : 13 ≤ 16)).trans hz
  have hx : (16777216:ℝ)*((B:ℝ)+1)*(Y:ℝ)^12 ≤ Z := by exact_mod_cast hh
  have h₀ : 0 ≤ ((B:ℝ)+1)*(Y:ℝ)^12 := by positivity
  unfold target precision allowance attempts
  rw [Nat.cast_pow]
  constructor <;> field_simp <;> linarith only [h₀,hx]

end ScaleChoice
end Mott.Wind
