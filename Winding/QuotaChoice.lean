module

public import Winding.Expense

/-! # One finite sample bound for all charts -/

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

variable {Y Z m : ℕ} {η ξ : ℝ}

theorem ample_eventually (ℓ : Layout H) (M : ℕ) (hη : 0 < η) (hξ : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ (m:ℝ)*η ∧
    2*(ℓ.K:ℝ)*(travelFee ℓ + (allowanceStep M (ξ^5))^2) <
      m*(allowanceStep M (ξ^5))^2 := by
  let x := (allowanceStep M (ξ^5))^2
  have hx : 0 < x := by unfold x allowanceStep; positivity
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hh.eventually (eventually_ge_atTop (1/η)),
    hh.eventually (eventually_gt_atTop (2*(ℓ.K:ℝ)*(travelFee ℓ+x)/x))]
    with m hm hn
  exact ⟨(div_le_iff₀ hη).mp hm,(div_lt_iff₀ hx).mp hn⟩

theorem quotas_resize (hx : n ≤ d) (hq : Quota ℓ M t k m ε ξ η) :
    Quota (ℓ.resize hx) M t k m ε ξ η :=
  ⟨hq.width,hq.inner,hq.ratio,hq.size,hq.count,hq.loss,hq.rate,hq.power,hq.early,hq.late⟩

def enoughFor (ℓ : Layout H) (z M Y m : ℕ) :=
  Quota ℓ M (H/2) (attempts Y) m (precision Y) (target z) (allowance Y) ∧
    1 ≤ (m:ℝ)*allowance Y

namespace Fit
variable (h : Fit b g K t v z H R B y σ)
include h

theorem early_fee (hy : y ≤ Y) :
    4*h.size.layout.cost * h.size.layout.K < (attempts Y:ℝ)*((precision Y)^5)^2 := by
  have hp := h.y_pos.trans_le hy
  rw [attempt_volume hp]
  refine h.early.trans_lt ?_
  have hh : 1 < (Y:ℝ) := by exact_mod_cast h.high.trans_le hy
  exact (Nat.cast_le.mpr hy).trans_lt (by nlinarith only [hh])

theorem enough_eventually (M : ℕ) (hy : y ≤ Y) (hz : Y^16 ≤ z) :
    ∀ᶠ m : ℕ in atTop, enoughFor h.size.layout z M Y m := by
  have hi := h.y_pos.trans_le hy
  have hg := h.space
  have hp := loss_pos hi
  filter_upwards [eventually_ge_atTop (attempts Y),
    ample_eventually h.size.layout M hp (h.fine hy).pos] with m hm he
  exact ⟨⟨by change 80*B ≤ H; omega,by change 72*B+H/2 ≤ H; omega,by omega,pow_pos hi _,
    hm,(economical (h.small.trans hy) hz).1,hp,(power_exact hi).le,h.early_fee hy,he.2⟩,he.1⟩

theorem all_enough (M a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ j ≤ a, enoughFor h.size.layout z M (unitAt b y j) m := by
  induction a with
  | zero =>
    filter_upwards [h.enough_eventually M (lower_unit _ _ _) (h.top 0)] with m hm j hj
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ a ih =>
    filter_upwards [ih,h.enough_eventually M (lower_unit _ _ _) (h.top (a+1))] with m hm he
    intro j hj
    rcases eq_or_lt_of_le hj with rfl|hj
    · exact he
    exact hm _ (by omega)

theorem pay (hj : j < chartCount b) :
    ((B:ℝ)+1) * precision (unitAt b y j) ≤ 2*allowance (unitAt b y (j+1))*(1/8) :=
  (economical (h.small.trans (lower_unit _ _ _)) (next_unit hj y).le).2

end Fit
end ScaleChoice
end Mott.Wind
