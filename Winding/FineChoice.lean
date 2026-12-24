module

public import Winding.ScaleChoice

/-! # Paying the crowding and spatial costs at every error rate -/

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
namespace Fit
variable (h : Fit b g K t v z H R B y σ)
include h

theorem y_pos : 0 < y := lt_of_lt_of_le (by decide) h.base
theorem high : 1 < y := lt_of_lt_of_le (by decide) h.base

theorem lower : y ≤ z := by
  rw [h.hierarchy]
  exact Nat.le_self_pow (factor_pos _).ne' _

theorem top (j : ℕ) : (unitAt b y j)^16 ≤ z := by
  rw [h.hierarchy]
  exact upper_unit h.y_pos _ _

theorem below (j : ℕ) : unitAt b y j ≤ z :=
  (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans (h.top j)

theorem target_pos : 0 < target z :=
  mul_pos (by norm_num) (one_div_pos.mpr h.size.realpos)

theorem target_lt : target z < 1 := by
  unfold target precision
  rw [mul_one_div,div_lt_iff₀ h.size.realpos]
  linarith only [h.size.large]

theorem fine (hy : y ≤ Y) : FineRate b (precision Y) := by
  have hp : 0 < (Y:ℝ) := Nat.cast_pos.mpr (h.y_pos.trans_le hy)
  have hb : (b:ℝ)^12 ≤ Y := by
    have hn : b^12 ≤ Y := by have := h.budget; omega
    exact_mod_cast hn
  have hh : (8:ℝ) ≤ Y := by exact_mod_cast (show 8 ≤ Y by have := h.base; omega)
  exact ⟨one_div_pos.mpr hp,one_div_le_one_div_of_le (by norm_num) hh,by
    rw [precision,mul_one_div,div_le_one hp]; exact hb⟩

theorem tiny (hy : y ≤ Y) : precision Y ≤ 1/1024 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 1024 ≤ Y by have := h.base; omega))

theorem trials (hy : y ≤ Y) : (b:ℝ)^6*precision Y ≤ 1/2 := by
  have hp : 0 < (Y:ℝ) := Nat.cast_pos.mpr (h.y_pos.trans_le hy)
  rw [precision,mul_one_div,div_le_div_iff₀ hp (by norm_num),one_mul,mul_comm]
  have hn := Nat.pow_le_pow_right h.size.layout.base_pos (by decide : 6 ≤ 12)
  change b^6 ≤ b^12 at hn
  exact_mod_cast ((Nat.mul_le_mul_left 2 hn).trans (h.budget.trans hy))

theorem precision_ge (hy : y ≤ Y) (hz : Y ≤ z) : precision z ≤ precision Y :=
  one_div_le_one_div_of_le (Nat.cast_pos.mpr (h.y_pos.trans_le hy)) (Nat.cast_le.mpr hz)

theorem counts (hr : Rows z M) (hy : y ≤ Y) :
    (options M H B K:ℝ) * (precision Y)^K ≤ (precision Y)^32768 := by
  have hm : options M H B K ≤ Y^(factor b * (100003+3*v)) := by
    rw [pow_mul]
    refine (h.size.options_le hr).trans (Nat.pow_le_pow_left ?_ _)
    rw [h.hierarchy]
    exact Nat.pow_le_pow_left hy _
  exact charge_power (by exact_mod_cast (h.y_pos.trans_le hy) : (1:ℝ) ≤ Y)
    (by exact_mod_cast hm) h.extra

theorem enlarged (hr : Rows z M) (hy : y ≤ Y) (hz : Y ≤ z) :
    Base h.size.layout g M (z^66000) (z^16) (precision Y) := by
  refine ⟨h.size.radix,h.size.pad,(h.fine hy).pos,h.tiny hy,h.trials hy,h.counts hr hy,
    h.size.range hr,pow_pos h.size.pos _,?_⟩
  exact h.size.price.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (pow_nonneg (one_div_pos.mpr h.size.realpos).le 5) (pow_le_pow_left₀ (one_div_pos.mpr h.size.realpos).le
      (h.precision_ge hy hz) 5) 2) (by positivity))

theorem space : 16777216*(B+1) ≤ H := h.small.trans (h.lower.trans h.size.height)

end Fit
end ScaleChoice
end Mott.Wind
