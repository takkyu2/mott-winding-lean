module

public import Mott.Dilution

/-! # The spatial and canonical error bounds at the chosen scales -/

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

theorem negligible (hk : 1 ≤ k) : 1/(z:ℝ)^k ≤ 1/10000 := by
  exact one_div_le_one_div_of_le (by norm_num) (h.large.trans (le_self_pow₀ h.one (by omega)))

include e

omit h in
theorem error_rate : ε^15 ≤ 1/1024 :=
  (pow_le_of_le_one e.grant.le (e.tiny.trans (by norm_num)) (by decide : 15 ≠ 0)).trans e.tiny

theorem unweighted :
    upperLoss ℓ.b ℓ.d ℓ.n 1 (ε^15) ≤ 1/(z:ℝ)^2000 :=
  h.root_error (pow_nonneg e.grant.le _) ((error_rate e).trans (by norm_num))
    zero_le_one (one_le_pow₀ h.origin)

theorem tall : upperLoss ℓ.b ℓ.d ℓ.n 1 (ε^15) ≤ ε^15 :=
  (h.unweighted e).trans ((small_weaken h.one (by decide : 1 ≤ 2000)).trans
    (by rw [pow_one]; exact e.tail))

theorem price_le :
    ℓ.price (D*(L:ℝ)^2) (ε^15) ≤ 2*(1/(z:ℝ)^2000) := by
  have ht : D*(L:ℝ)^2 ≤ (L:ℝ)^3 := by
    rw [pow_succ' (L:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (e.cost.trans h.ratio) (sq_nonneg _)
  rw [Layout.price,two_mul]
  exact add_le_add (h.root_error (pow_nonneg e.grant.le _)
    ((error_rate e).trans (by norm_num)) (mul_nonneg e.fee.le (sq_nonneg _)) ht) (h.tax_le e.cost)

theorem risk_zero :
    ℓ.risk 0 (D*(L:ℝ)^2) (ε^15) ≤ 1/128 := by
  rw [Layout.risk,pow_zero,pow_one]
  linarith only [h.price_le e,error_rate e,h.negligible (by decide : 1 ≤ 2000)]

theorem discard :
    ε^4 + 2*(ℓ.risk 0 (D*(L:ℝ)^2) (ε^15) + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3) ≤ 1/8 := by
  have he := (pow_le_of_le_one e.grant.le (e.tiny.trans (by norm_num))
    (by decide : 4 ≠ 0)).trans e.tiny
  linarith only [he,h.risk_zero e,h.reserve_bound,h.negligible (by decide : 1 ≤ 2000)]

theorem scarce :
    ℓ.risk 0 (D*(L:ℝ)^2) (ε^15) + ε + 1/(z:ℝ)^60 ≤ 1/32 := by
  linarith only [h.risk_zero e,e.tiny,h.negligible (by decide : 1 ≤ 60)]

theorem chain (hk : 2*u ≤ k) :
    ℓ.risk k (D*(L:ℝ)^2) (ε^15) ≤ 1/(z:ℝ)^1999 := by
  rw [Layout.risk]
  have hh := h.local_error (pow_nonneg e.grant.le _) ((error_rate e).trans (by norm_num)) hk
  refine le_trans ?_ (small_sum h.one (by linarith only [h.large] : (6:ℝ) ≤ z)
    (by decide : 1999 < 2000))
  linarith only [hh,h.price_le e]

theorem noise_le : ℓ.noise (90*u) (z^76) (ε^15) ≤ 1/(z:ℝ)^1400 := by
  let a := upperLoss ℓ.b ℓ.d ℓ.n 1 (ε^15)
  have hh := h.local_error (pow_nonneg e.grant.le _) ((error_rate e).trans (by norm_num))
    (by omega : 2*u ≤ 90*u)
  have ha : a ≤ 1/(z:ℝ)^2000 := h.unweighted e
  have he : a + 2*1*(ε^15)^(2^(90*u)) ≤ 1/(z:ℝ)^1999 := by
    refine le_trans ?_ (small_sum h.one (by linarith only [h.large] : (3:ℝ) ≤ z)
      (by decide : 1999 < 2000))
    linarith only [ha,hh]
  have hp := small_mul h.one (Nat.cast_nonneg _) h.bulk_le he (by decide : 507+1401 ≤ 1999)
  have hb := ha.trans (small_weaken h.one (by decide : 1401 ≤ 2000))
  refine (add_le_add hb hp).trans ?_
  rw [← two_mul]
  exact small_sum h.one (by linarith only [h.large]) (by decide)

end Climb
end Atlas
end Mott
