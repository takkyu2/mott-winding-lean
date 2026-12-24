module

public import Winding.Interval

/-! # A finer, still sparse stratification inside each large box -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

variable {Ω : Type} {A : Point → Prop} {P : Weighted Ω} {test : Ω → Point → Prop}
  {V U : Finset Point} {k l j n : ℕ} {θ : ℝ}

def fine (u : ℕ) := 142*u - u/4

theorem fine_sub (u : ℕ) : fine u ≤ 212*u := by unfold fine; omega

theorem fine_low (u : ℕ) : 2*u ≤ fine u := by unfold fine; omega

theorem ample_space (h : Climb ℓ g u z L) :
    (ℓ.b^(212*u-fine u))^3 = ℓ.capacity * ℓ.b^(3*(u/4)) := by
  have he : ℓ.capacity = (ℓ.b^(70*u))^3 := by
    rw [h.cap,h.power,← pow_mul]
  rw [he,← pow_mul,← pow_mul,← pow_add]
  congr 1
  unfold fine
  omega

theorem fine_scale (h : Climb ℓ g u z L) :
    (4:ℝ)^(212*u)*((ℓ.b:ℝ)^(212*u-fine u))^3 ≤ (ℓ.σ^(212*u))^2 := by
  refine le_trans ?_ (h.radix.charge u (d := 211) (a := 212) (by have := h.radix.size; omega))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  apply pow_le_pow_right₀ (by exact_mod_cast ℓ.base_pos)
  unfold fine; omega

theorem large_grid (h : Climb ℓ g u z L) :
    (2:ℕ)^(8*u)*ℓ.capacity ≤ Fintype.card (ℓ.Offset (212*u) (fine u)) := by
  have hm : 8 ≤ u := by
    by_contra! he
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ 7)
    have := h.radix.size; have := h.middle; omega
  unfold Layout.Offset
  rw [site_card,ample_space h,mul_comm, h.radix.exp]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by decide)
    (le_trans (by omega : 8*u ≤ 4096*(3*(u/4))) (Nat.mul_le_mul_right _ h.radix.size))

theorem grid_room (h : Climb ℓ g u z L) (hk : k ≤ 2*u) :
    256*(2:ℝ)^k * ℓ.capacity ≤ Fintype.card (ℓ.Offset (212*u) (fine u)) := by
  have hm : 2 ≤ u := by
    by_contra! he
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ 1)
    have := h.radix.size; have := h.middle; omega
  have he : 256*(2:ℕ)^k ≤ 2^(8*u) := by
    rw [show 256 = 2^8 from rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast (Nat.mul_le_mul_right ℓ.capacity he).trans (large_grid h)

theorem cap_high (h : Climb ℓ g u z L) (hd : D ≤ z) :
    D * (L:ℝ)^2 ≤ Real.exp ℓ.capacity := by
  have hm : (L:ℝ)^12 ≤ (2:ℝ)^ℓ.capacity := by rw [h.cap]; exact_mod_cast h.high
  calc
    _ ≤ L * (L:ℝ)^2 := mul_le_mul_of_nonneg_right (hd.trans h.ratio) (sq_nonneg _)
    _ = (L:ℝ)^3 := by ring
    _ ≤ (L:ℝ)^12 := pow_le_pow_right₀ h.origin (by decide)
    _ ≤ (2:ℝ)^ℓ.capacity := hm
    _ ≤ Real.exp ℓ.capacity := by
      have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
      simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ zero_le_two he ℓ.capacity

end Mott.Wind
