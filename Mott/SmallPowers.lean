module

public import Mott.Geometry

/-! # Error arithmetic, keeping spatial powers symbolic -/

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
variable {x y a : ℝ} {j : ℕ}

theorem small_product (hy : 1 ≤ y) (hx : x ≤ y^j) (hk : j+k ≤ n) :
    x * (1/y^n) ≤ 1/y^k := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans
    (by rw [← pow_add]; exact pow_le_pow_right₀ hy hk)

theorem small_mul (hy : 1 ≤ y) (hx : 0 ≤ x) (hx' : x ≤ y^j)
    (ha : a ≤ 1/y^n) (hk : j+k ≤ n) :
    x*a ≤ 1/y^k := (mul_le_mul_of_nonneg_left ha hx).trans (small_product hy hx' hk)

theorem small_ratio (hy : 1 ≤ y) (hx : x ≤ y) (hk : k < n) :
    x / y^n ≤ 1/y^k := by
  rw [← mul_one_div]
  exact small_product hy (hx.trans_eq (pow_one y).symm) (by omega)

theorem small_sum (hy : 1 ≤ y) (hx : x ≤ y) (hk : k < n) :
    x * (1/y^n) ≤ 1/y^k := small_product hy (hx.trans_eq (pow_one y).symm) (by omega)

theorem small_weaken (hy : 1 ≤ y) (hk : k ≤ n) :
    1/y^n ≤ 1/y^k := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hy hk)

theorem halve_pow (ha : 0 ≤ a) (hh : a ≤ 1/2) {y : ℝ} (hy : 0 < y)
    (he : y ≤ 2^n) : a^n ≤ 1 / y := by
  refine (pow_le_pow_left₀ ha hh n).trans ?_
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le hy he

namespace Climb
variable (h : Climb ℓ g u z L)
include h

theorem local_error (ha : 0 ≤ a) (hh : a ≤ 1/2) (hk : 2*u ≤ k) :
    a^(2^k) ≤ 1/(z:ℝ)^2000 := by
  have hp := h.realpos
  refine halve_pow ha hh (by positivity) ?_
  rw [h.binary,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  rw [show g*u*2000 = 2000*g*u by ring]
  refine (Nat.mul_le_mul h.middle (below_binary u)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem root_error (ha : 0 ≤ a) (hh : a ≤ 1/2) (hd : 0 ≤ D) (ht : D ≤ (L:ℝ)^3) :
    upperLoss ℓ.b ℓ.d ℓ.n D a ≤ 1/(z:ℝ)^2000 := by
  have hp := h.realpos
  have hl := h.origin
  have ho : 0 < (L:ℝ) := zero_lt_one.trans_le hl
  have he : (L:ℝ)^12 ≤ 2^(2^ℓ.n) := by
    rw [show 2^ℓ.n = z^210 from h.cap]
    exact_mod_cast h.high
  have hs : ((↑((ℓ.b^(ℓ.d-ℓ.n))^3:ℕ)):ℝ) ≤ (L:ℝ)^3 := by
    refine le_trans ?_ h.volume
    rw [Layout.space,Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr _) _
    exact (Nat.pow_le_pow_right ℓ.base_pos (Nat.sub_le _ _)).trans
      (Nat.le_mul_of_pos_left _ ℓ.width)
  have hm : 1/(L:ℝ)^6 ≤ 1/(z:ℝ)^2000 :=
    one_div_le_one_div_of_le (by positivity) ((h.subvolume (by omega : 2000 ≤ 10000+1000*g)).trans
      (by simpa using pow_le_pow_right₀ hl (show 1 ≤ 6 by decide)))
  unfold upperLoss
  rw [← mul_assoc]
  exact (small_mul hl (by positivity) ((mul_le_mul hs ht hd (by positivity)).trans_eq
    (pow_add _ 3 3).symm) (halve_pow ha hh (by positivity) he)
    (by decide : (3+3)+6 ≤ 12)).trans hm

end Climb
end Atlas
end Mott
