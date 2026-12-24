module

public import Mott.SmallPowers

/-! # Explicit margins after converting from physical sites to coarse cubes -/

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

theorem vanishes {e : ℕ} {x y : ℝ} (hy : 0 < y) (he : e+2000 ≤ 10000+1000*g)
    (hx : x ≤ (z:ℝ)^e) (hl : L ≤ y) :
    x/y ≤ 1/(z:ℝ)^2000 := by
  have := h.realpos
  rw [div_le_div_iff₀ hy (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans
    (by rw [← pow_add]; exact (h.subvolume he).trans hl)

theorem fringe_le :
    ℓ.fringe (90*u) (z^76) ≤ 1/(z:ℝ)^2000 := by
  have hb := ℓ.base_pos
  have hh := ℓ.side_pos ℓ.d
  have hb' : 6*ℓ.b ≤ z := by
    have hb : 0 < 6*ℓ.b := by positivity
    have hc : (6*ℓ.b)^3 ≤ z := by exact_mod_cast (show (6*(ℓ.b:ℝ))^3 ≤ z from h.cover)
    exact le_trans (by simpa using Nat.pow_le_pow_right hb (show 1 ≤ 3 by decide)) hc
  have ht : (6:ℝ) ≤ z := by linarith only [h.large]
  rw [Layout.fringe,← mul_div_mul_left _ _ (by positivity : (6:ℝ)*ℓ.b ≠ 0)]
  apply h.vanishes (e := 170) (by positivity) (by omega) _ (by exact_mod_cast h.wide)
  have hr : (radius ℓ (90*u) (z^76):ℝ) ≤ (z:ℝ)^168 := by exact_mod_cast h.radius_le
  calc
    _ ≤ (z:ℝ)*(z*z^168) := mul_le_mul (by exact_mod_cast hb')
      (mul_le_mul ht hr (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

theorem reserve_bound :
    ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3 ≤ 1/(z:ℝ)^2000 := by
  have hb := ℓ.base_pos
  have hh := ℓ.width
  have hp := h.realpos
  have hm : (L:ℝ) ≤ (6*(ℓ.b:ℝ)*H) * ((ℓ.b^ℓ.d:ℕ):ℝ)^3 := by
    have he : (L:ℝ) ≤ 6*ℓ.b*(H*(ℓ.b^ℓ.d:ℕ):ℕ) := by exact_mod_cast h.wide
    refine he.trans ?_
    push_cast
    rw [← mul_assoc (6 * (ℓ.b:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hl : (1:ℝ) ≤ ℓ.b := by exact_mod_cast hb
    exact le_self_pow₀ (one_le_pow₀ hl) (by decide)
  rw [← mul_div_mul_left _ _ (by positivity : (6:ℝ)*ℓ.b*H ≠ 0)]
  apply h.vanishes (e := 213) (by positivity) (by omega) _ hm
  rw [h.cap,Nat.cast_pow]
  have hw : (ℓ.b:ℝ) ≤ z := by
    rw [h.level]; exact Nat.cast_le.mpr (by simpa using Nat.pow_le_pow_right hb h.start)
  have ht : (6:ℝ) ≤ z := by linarith only [h.large]
  have hs : (H:ℝ) ≤ z := by exact_mod_cast h.side
  calc
    _ ≤ (z:ℝ)*z*z*z^210 := by gcongr
    _ = _ := by ring

theorem denominator :
    (L:ℝ)^3 ≤ (z:ℝ)^(4+630*g) * ((ℓ.b^(ℓ.d-ℓ.n):ℕ):ℝ)^3 := by
  have he : ℓ.space = (H:ℝ)^3 * ((z:ℝ)^(630*g) * ((ℓ.b^(ℓ.d-ℓ.n):ℕ):ℝ)^3) := by
    have hm : ℓ.b^ℓ.d = z^(210*g)*ℓ.b^(ℓ.d-ℓ.n) := by
      rw [← h.reserve,← pow_add,Nat.add_sub_of_le ℓ.height]
    rw [Layout.space,Layout.sideAt,hm,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_pow,
      mul_pow,← pow_mul,show 210*g*3 = 630*g by ring]
  have hu : (H:ℝ) ≤ z := Nat.cast_le.mpr h.side
  rw [← Nat.cast_pow]
  refine h.mass.trans ?_
  rw [he]
  refine le_trans (mul_le_mul h.cover
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 3) (by positivity))
    (by positivity) (by positivity)) ?_
  rw [pow_add]; ring_nf; exact le_rfl

theorem tax_le (hd : D ≤ z) :
    ℓ.n * ℓ.tax (D*(L:ℝ)^2) ≤ 1/(z:ℝ)^2000 := by
  have hb := ℓ.base_pos
  have hp := h.realpos
  have hl := h.origin
  have hL := zero_lt_one.trans_le hl
  have hn : (ℓ.n:ℝ) ≤ (z:ℝ)^210 := by
    exact_mod_cast (below_binary ℓ.n).trans_eq h.cap
  rw [Layout.tax,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (z:ℝ)^(4+630*g))
  refine le_trans ?_ h.denominator
  have he : (2:ℝ) ≤ z := by linarith only [h.large]
  calc
    _ ≤ (z:ℝ)^(4+630*g) * (z^210 * (z * (z * (L:ℝ)^2)) * z^2000) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
          zero_le_two) (Nat.cast_nonneg _)) (by positivity)) (by positivity) |>.trans
        (by gcongr)
    _ = (z:ℝ)^(2216+630*g) * (L:ℝ)^2 := by ring
    _ ≤ L*(L:ℝ)^2 := mul_le_mul_of_nonneg_right (h.subvolume (by omega)) (by positivity)
    _ = _ := by ring

end Climb
end Atlas
end Mott
