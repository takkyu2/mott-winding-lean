module

-- Adapted from mott-cycles-3d-lean: remove the row-length factor from rush_bound.

public import Mott.Quality

/-! # Two disjoint ranges of orbit lengths and the deterministic price of their upper edge -/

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
variable (e : ClimbExtra ℓ N M z D ε r)

theorem interval {a : ℕ} (ha : 60 ≤ a) :
    z^60+z^a+1 ≤ z^(a+1) := by
  have hp := h.pos
  have hw := Nat.pow_le_pow_right hp ha
  have ht : 0 < z^a := by positivity
  have he := scaled_height hp (by have := h.ten; omega : 3 ≤ z) (Nat.lt_succ_self a)
  change 3*z^a ≤ z^(a+1) at he
  omega

theorem fits {a : ℕ} (ha : 60 ≤ a) (ha' : a ≤ 207) :
    2^(z^60+z^a) ≤ L^3 := by
  have hv : 0 < L := lt_of_lt_of_le (by positivity) h.low
  refine le_trans ?_ (le_trans h.low (by simpa using Nat.pow_le_pow_right hv (show 1 ≤ 3 by decide)))
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by have := h.interval ha; omega)
    (Nat.pow_le_pow_right h.pos (by omega : a+1 ≤ 208))

theorem band :
    ℓ.factor (212*u) (204*u) * coverCost ℓ.b ≤
      1/(z:ℝ)^30 * ↑(z^60:ℕ) := by
  have hp := h.realpos
  rw [h.factor,Nat.cast_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (z:ℝ)^24 * z * z^30 := by have := h.cover; gcongr
    _ = (z:ℝ)^55 := by ring
    _ ≤ _ := pow_le_pow_right₀ h.one (by decide)

include e

theorem rush_bound : rush ℓ N M 1 ≤ z^(7+630*g) := by
  have hp := h.pos
  have ht : M+1+1 ≤ z^3 := by
    have hm := e.slots
    have he := scaled_height (d := 2) hp (by have := h.ten; omega : 2 ≤ z)
      (by decide : 2 < 3)
    rw [sq] at he
    have : z ≤ z*z := Nat.le_mul_of_pos_left _ hp
    omega
  rw [rush,one_mul,h.reserve]
  calc
    _ ≤ z^3 * (z*z^3*(z^(210*g))^3) := by
      exact Nat.mul_le_mul ht (Nat.mul_le_mul_right _ (Nat.mul_le_mul e.slots
        (Nat.pow_le_pow_left h.side _)))
    _ = _ := by rw [pow_add,← pow_mul,show 210*g*3 = 630*g by ring]; ring

theorem shadow_bound :
    (rush ℓ N M 1:ℝ) * coverCost ℓ.b ≤ 1/(z:ℝ)^60 * 2^(z^70) := by
  have hp := h.realpos
  have hb : (rush ℓ N M 1:ℝ) ≤ (z:ℝ)^(7+630*g) := by exact_mod_cast h.rush_bound e
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (z:ℝ)^(7+630*g) * z * z^60 := mul_le_mul_of_nonneg_right
      (mul_le_mul hb h.cover (coverCost_pos ℓ.base_pos).le (by positivity)) (by positivity)
    _ = (z:ℝ)^(68+630*g) := by ring
    _ ≤ _ := h.polynomial (by omega) (by decide)

theorem cuts :
    Cuts ℓ N M (L^3) (212*u) (204*u) (z^60) (z^70) (z^160) (coverCost ℓ.b)
      (1/(z:ℝ)^30) (1/(z:ℝ)^60) (2^(z^206)) (2^(z^71)) (2^(z^160)) := by
  have hp := h.pos
  exact ⟨h.mass,coverCost_pos ℓ.base_pos,by positivity,h.fits (by decide) (by decide),
    h.fits (by decide) (by decide),
    pow_le_pow_right₀ (by norm_num) (h.interval (by decide : 60 ≤ 70)),
    pow_le_pow_right₀ (by norm_num) ((h.interval (by decide : 60 ≤ 160)).trans
      (Nat.pow_le_pow_right hp (by decide))),le_rfl,h.band,h.shadow_bound e⟩

end Climb
end Atlas
end Mott
