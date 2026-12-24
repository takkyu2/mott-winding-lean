module

public import Winding.RouteMargin

/-! # Rates for walks that can turn through all three axes -/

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

namespace Fit
variable (h : Fit b g K t v z H R B y σ)
include h

theorem rules (hr : Rows z M) (he : n ≤ d)
    (hc : Climb (h.size.layout.resize he) g u Z L)
    (hx : ClimbExtra h.size.layout N M Z D (precision z) r)
    (hw : (↑(b^(4*m):ℕ):ℝ) ≤ Z)
    (hm : ∀ j ≤ Bridge.depth b, enoughFor h.size.layout z M (unitAt b y j) m) :
    Route.Rules (h.size.layout.resize he) M (z^66000) (z^16) (H/2) m u (precision z) (target z)
      (fun j => precision (unitAt b y j)) (fun j => allowance (unitAt b y j))
      (fun j => attempts (unitAt b y j)) := by
  refine ⟨(h.size.base hr).costs he hc hx,h.fine h.lower,enough_depth hc hw,?_,?_,?_,?_,?_,?_⟩
  · exact fun j _ => h.precision_ge (lower_unit _ _ _) (h.below j)
  · exact fun j _ => (h.enlarged hr (lower_unit _ _ _) (h.below j)).costs he hc
      (h.enlarge_extra hx (lower_unit _ _ _) (h.below j))
  · exact fun j _ => h.fine (lower_unit _ _ _)
  · exact fun j hj => quotas_resize he (hm j hj).1
  · exact fun j hj => (hm j hj).2
  exact fun j hj => (economical (h.small.trans (lower_unit _ _ _)) (next_unit_full hj y).le).2

end Fit

end Mott.Wind.ScaleChoice
