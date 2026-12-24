module

public import Winding.QuotaChoice
public import Winding.Itinerary

/-! # Assembling the common itinerary after resizing the spatial layout -/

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

variable {Y Z m : ℕ}

theorem enough_depth (hc : Climb ℓ g u Z L) (hY : (↑(ℓ.b^(4*m):ℕ):ℝ) ≤ Z) :
    4*m ≤ 2^(8*u) := by
  have ht : ℓ.b^(4*m) ≤ Z := by exact_mod_cast hY
  have hh : 4*m ≤ u := by
    by_contra! he
    rw [hc.level] at ht
    exact not_le_of_gt (Nat.pow_lt_pow_right hc.radix.base he) ht
  exact (hh.trans (by omega : u ≤ 8*u)).trans (below_binary _)

namespace Fit
variable (h : Fit b g K t v z H R B y σ)
include h

theorem enlarge_extra (hx : ClimbExtra h.size.layout N M Z D (precision z) r)
    (hl : y ≤ Y) (hu : Y ≤ z) :
    ClimbExtra h.size.layout N M Z D (precision Y) r :=
  ⟨hx.fee,hx.cost,hx.rows,hx.slots,hx.travel,hx.rate,hx.bound,hx.back,
    (h.fine hl).pos,h.tiny hl,h.trials hl,
    hx.tail.trans (pow_le_pow_left₀ hx.grant.le (h.precision_ge hl hu) _),hx.weight,hx.hops⟩

theorem assemble (hr : Rows z M) (he : n ≤ d)
    (hc : Climb (h.size.layout.resize he) g u Z L)
    (hx : ClimbExtra h.size.layout N M Z D (precision z) r)
    (hw : (↑(b^(4*m):ℕ):ℝ) ≤ Z)
    (hm : ∀ j ≤ chartCount b, enoughFor h.size.layout z M (unitAt b y j) m) :
    Itinerary (h.size.layout.resize he) M (z^66000) (z^16) (H/2) m u (precision z) (target z)
      (fun j => precision (unitAt b y j)) (fun j => allowance (unitAt b y j))
      (fun j => attempts (unitAt b y j)) := by
  refine ⟨(h.size.base hr).costs he hc hx,h.fine h.lower,enough_depth hc hw,?_,?_,?_,?_,?_,?_⟩
  · exact fun j _ => h.precision_ge (lower_unit _ _ _) (h.below j)
  · exact fun j _ => (h.enlarged hr (lower_unit _ _ _) (h.below j)).costs he hc
      (h.enlarge_extra hx (lower_unit _ _ _) (h.below j))
  · exact fun j _ => h.fine (lower_unit _ _ _)
  · exact fun j hj => quotas_resize he (hm j hj).1
  · exact fun j hj => (hm j hj).2
  exact fun j hj => h.pay hj

end Fit
end ScaleChoice
end Mott.Wind
