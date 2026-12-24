module

public import Mott.InsertPrice

/-! # The complete numerical data for the two-cut comparison -/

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

theorem normalized_error :
    2*(1/(z:ℝ)^30) + 8*(z:ℝ)^2*(1/(z:ℝ)^30) ≤ 1/(z:ℝ)^24 := by
  rw [← add_mul]
  apply small_product h.one _ (by decide : 3+24 ≤ 30)
  have he : (1:ℝ) ≤ (z:ℝ)^2 := one_le_pow₀ h.one
  have ht : (10:ℝ) ≤ z := by linarith only [h.large]
  rw [pow_succ' (z:ℝ) 2]
  linarith only [he,mul_le_mul_of_nonneg_right ht (sq_nonneg (z:ℝ))]

theorem variation :
    12*(z:ℝ)^2*(1/(z:ℝ)^24) ≤ (1/(z:ℝ)^10)^2 := by
  rw [div_pow,one_pow,← pow_mul]
  apply small_product h.one _ (by decide : 3+10*2 ≤ 24)
  rw [pow_succ' (z:ℝ) 2]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.large]) (sq_nonneg _)

theorem coarse :
    (1/(z:ℝ)^24)/2 + 16*↑(ℓ.b^(212*u-204*u):ℕ)*(1/(z:ℝ)^10) ≤ 1/16 := by
  rw [h.grid,Nat.cast_pow]
  have he : 16*(z:ℝ)^8 ≤ (z:ℝ)^9 := by
    rw [pow_succ' (z:ℝ) 8]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.large]) (by positivity)
  have hh := (small_product h.one he (by decide : 9+1 ≤ 10)).trans
    (h.negligible le_rfl)
  linarith only [hh,h.negligible (by decide : 1 ≤ 24)]

def measurements (h : Climb ℓ g u z L) (e : ClimbExtra ℓ N M z D ε r) :
    Measurements ℓ N M (L^3) r (D*(L:ℝ)^2) (coverCost ℓ.b) ε where
  l := 212*u
  j := 142*u
  k := 204*u
  i := 90*u
  m := z^76
  W := z^60
  d₁ := z^70
  d₂ := z^160
  Z := z
  ξ := 1/(z:ℝ)^30
  δ := 1/(z:ℝ)^36
  η := 1/(z:ℝ)^24
  ρ := 1/(z:ℝ)^60
  α := 1/(z:ℝ)^10
  dx := 1/(z:ℝ)^30
  u := 1/(z:ℝ)^1024
  X := 2^(z^206)
  U := 2^(z^71)
  V := 2^(z^160)
  quality := h.quality e
  cuts := h.cuts e
  funding := h.funding
  insert := h.insert e
  error := by positivity
  fit := h.normalized_error
  sign := by positivity
  variation := h.variation
  coarse := h.coarse

end Climb
end Atlas
end Mott
