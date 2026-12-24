module

public import Mott.Climb

/-! # Simultaneous realization of the three spatial subdivisions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter
open BoxGrid
namespace Atlas

variable {b g u z H N M : ℕ} {σ : ℝ} {ℓ : Layout H}
variable {q D ε r : ℝ}

set_option exponentiation.threshold 4096
namespace Climb
variable (h : Climb ℓ g u z L)
include h

theorem strata : ℓ.Density (212*u) (142*u) := by
  have he : (ℓ.b^(212*u-142*u))^3 = z^210 := by
    rw [show 212*u-142*u = 70*u by omega,h.power,← pow_mul]
  refine ⟨by omega,h.cutoff,he.trans h.cap.symm,?_⟩
  rw [← Nat.cast_pow,← Nat.cast_pow,he,h.level]
  exact h.radix.charge u (by have := h.radix.size; omega)

theorem rings : Bands ℓ (90*u) (z^76) := by
  refine ⟨le_trans (by omega) h.small_depth,h.radix.wide,h.pad,?_,?_⟩
  · rw [h.cap]
    exact Nat.pow_le_pow_right h.pos (by decide)
  rw [h.level]
  exact h.radix.charge u (by have := h.radix.size; omega)

theorem grid : ℓ.b^(212*u-204*u) = z^8 := by
  rw [show 212*u-204*u = 8*u by omega,h.power]

theorem factor : ℓ.factor (212*u) (204*u) = (z:ℝ)^24 := by
  rw [Layout.factor,h.grid,Nat.cast_pow,← pow_mul]

theorem adjacent : 3 ≤ ℓ.b^(212*u-204*u) := by
  rw [h.grid]
  have := h.ten
  exact (by omega : 3 ≤ z).trans (by simpa using Nat.pow_le_pow_right h.pos (show 1 ≤ 8 by decide))

theorem representative : 2*((H:ℝ)^3*2^(204*u)) ≤ z := by
  rw [← mul_assoc]
  have hh : 2*(H:ℝ)^3 ≤ 2^u := by exact_mod_cast h.single
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [h.binary,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := h.radix.size
  linarith only [Nat.mul_le_mul_right u (by omega : 205 ≤ g)]

theorem radius_le : radius ℓ (90*u) (z^76) ≤ z^168 := by
  have ht : 8*H ≤ z := by have := h.frame; omega
  have hp := h.pos
  have he : z^76 + 1 ≤ 2*z^76 := by
    have : 0 < z^76 := by positivity
    omega
  rw [radius,BoxGrid.span,h.power]
  calc
    _ ≤ 4*(H*z^90)*(2*z^76) := Nat.mul_le_mul_left _ he
    _ = 8*H*z^(90+76) := by ring
    _ ≤ _ := scaled_height hp ht (by decide)

theorem bulk_le : ℓ.bulk (90*u) (z^76) ≤ (z:ℝ)^507 := by
  have hp := h.pos
  have hh : 2*radius ℓ (90*u) (z^76)+1 ≤ z^169 := by
    have ht := scaled_height (d := 168) hp (by have := h.ten; omega : 3 ≤ z)
      (by decide : 168 < 169)
    have := h.radius_le
    have : 0 < z^168 := by positivity
    omega
  have hn := Nat.pow_le_pow_left hh 3
  rw [← pow_mul] at hn
  unfold Layout.bulk
  exact_mod_cast (show (2*radius ℓ (90*u) (z^76)+1)^3 ≤ z^507 from hn)

theorem cluster_size : (ℓ.sideAt (212*u):ℝ)^3 ≤ (z:ℝ)^639 := by
  have hn := Nat.pow_le_pow_left
    (scaled_height h.pos h.side (by decide : 212 < 213)) 3
  rw [← pow_mul] at hn
  rw [h.extent]
  exact_mod_cast (show (H*z^212)^3 ≤ z^639 from hn)

theorem cost_order :
    ((L^3:ℕ):ℝ) ≤ (Fintype.card (ℓ.Index (212*u)):ℝ) * (z:ℝ)^640 := by
  refine h.mass.trans ?_
  rw [← h.index_count,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [pow_succ' (z:ℝ) 639]
  exact mul_le_mul h.cover h.cluster_size (by positivity) (by positivity)

end Climb
end Atlas
end Mott
