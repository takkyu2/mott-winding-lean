module

public import Winding.LevelBudget

/-! # A finite sum of bounded signals recovers a fixed fraction of a capped energy -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}

open Probe

def width (L R : ℝ) := 2*(L+R)
def price (L R H : ℝ) := 4*(2*width L R + H)

theorem width_le (hL : 0 < L) (hR : 0 ≤ R) : L ≤ width L R := by
  unfold width
  linarith

theorem price_pos (hL : 0 < L) (hR : 0 ≤ R) (hH : 0 ≤ H) : 0 < price L R H := by
  unfold price width
  positivity

theorem capture (hL : 0 < L) (hH : 0 ≤ H) (hR : 0 ≤ R) (hx : x^2 ≤ L)
    (hn : width L R ≤ level L n) (y : ℝ) :
    cappedSquare R y / price L R H ≤ bonus L H x y (n+1) := by
  rw [cappedSquare]
  split
  next hy =>
    exact bonus_level hL hH (width_le hL hR) hn hx (by
      unfold width
      linarith only [hx,hy,sq_nonneg (x+y)])
  rw [zero_div]
  exact bonus_nonneg hL hH _ _ _

theorem signal_gain (hL : 0 < L) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hv : 0 < v) (hv' : v ≤ 1) (hx : x^2 ≤ v^2*L)
    (hn : width L R ≤ level L n) (y : ℝ) :
    cappedSquare R y / price L R H - y^2/(L+H) * (6*v) ≤ signal L H x y (n+1) := by
  have he : x^2 ≤ L := hx.trans (mul_le_of_le_one_left hL.le
    (pow_le_one₀ hv.le hv'))
  exact (sub_le_sub_right (capture hL hH hR he hn y) _).trans (signal_small hL hH hv _ _ hx)

theorem enough_levels (hL : 0 < L) (R : ℝ) : ∀ᶠ n : ℕ in atTop, width L R ≤ level L n := by
  have hh := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_mul_atTop hL
  exact hh.eventually (eventually_ge_atTop _)

end Mott.Wind.Level
