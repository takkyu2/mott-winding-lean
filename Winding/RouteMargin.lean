module

public import Winding.RouteTime

/-! # Fixed spatial margins and the eventual room for the root tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.ScaleChoice
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Schedule
set_option exponentiation.threshold 200000
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}
variable {Y Z m m₁ : ℕ}

theorem root_level (hb : 1 < b) (H : ℕ) :
    ∃ m, 8192 ≤ m ∧ Bridge.enough H b m := by
  have he := (pow_unbounded hb).eventually
    (eventually_ge_atTop (8*Bridge.factor H b*Bridge.charts b))
  exact ((eventually_ge_atTop 8192).and he).exists

theorem room_level (hc : Climb ℓ g u Z L)
    (hy : (↑(ℓ.b^(m₁+1):ℕ):ℝ) ≤ Z) : m₁ < ℓ.n := by
  have ht : ℓ.b^(m₁+1) ≤ Z := by exact_mod_cast hy
  have hh : m₁+1 ≤ u := by
    by_contra! he
    rw [hc.level] at ht
    exact not_le_of_gt (Nat.pow_lt_pow_right hc.radix.base he) ht
  rw [hc.depth]
  exact hh.trans (Nat.le_mul_of_pos_left _ (by have := hc.radix.size; omega))

namespace Fit
variable (h : Fit b g K t v z H R B y σ)
include h

theorem margin_space (hr : Rows z M) : Back.fits h.size.layout M := by
  have hs := h.size.small
  have hi := h.size.long
  have hz := h.size.pos
  have hv := h.size.high
  have hp : z^100002 * z + z ≤ z^100004 := by
    have hl : 2 ≤ z := by omega
    have hd := Nat.pow_le_pow_right hz (by decide : 1 ≤ 100003)
    rw [pow_one] at hd
    rw [← pow_succ]
    exact (by omega : z^100003 + z ≤ z^100003 * 2).trans
      ((Nat.mul_le_mul_left _ hl).trans_eq (pow_succ _ _).symm)
  change (M+1)*B + 32*B + 8 ≤ H
  rw [h.size.side]
  exact (show (M+1)*B + 32*B + 8 ≤ z^100002 * z + z from by
    have := Nat.mul_le_mul hr.upper (by omega : B ≤ z)
    omega).trans (hp.trans (Nat.pow_le_pow_right hz (by omega)))

theorem margins (hr : Rows z M) (he : n ≤ d)
    (hc : Climb (h.size.layout.resize he) g u Z L)
    (hm : 8192 ≤ m₁) (he' : Bridge.enough H b m₁)
    (hy : (↑(b^(m₁+1):ℕ):ℝ) ≤ Z) :
    Route.Margin (h.size.layout.resize he) M m₁ :=
  ⟨rfl,hm,room_level hc hy,he',h.margin_space hr,
    pow_pos (by have := h.size.long; omega : 0 < t) 2⟩

end Fit

end Mott.Wind.ScaleChoice
