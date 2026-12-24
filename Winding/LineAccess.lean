module

public import Winding.LineBudget

/-! # Charging the last leg of the path to a clean landscape -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Lines
set_option synthInstance.maxSize 512

open BoxGrid Atlas Shell
variable {H R V a k b : ℕ} {ℓ : Layout H} {x y z p X : Point}
  {A E : Point → Prop} {f e : Point → ℝ} {σ C w : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point} {w₀ : β → ℝ} {Z : Finset Point}
variable {G : Point → Prop}

theorem grant (h : Terrain H ℓ.B (ℓ.jointTree A E 0) G f
    (pile J a₀ w₀ H) (lineCost ℓ.B ℓ.a ^ 2))
    (hc : clean ℓ A E p) (hn : Near R y x) (hy : parent H y = p)
    (hr : R+32*ℓ.B ≤ H) (hm : G x)
    (hd : |w - f x| ≤ C * Real.sqrt (pile J a₀ w₀ H x)) :
    accessPoint ℓ A E ℓ.h (patched H ℓ.B G f) (priceAt ℓ C J a₀ w₀) p w := by
  have hh : Safe H (32*ℓ.B) (ℓ.jointTree A E 0) x := by
    intro t ht
    have hp : Near 1 p (parent H t) := hy ▸ close_box ℓ.width (hn.trans ht) hr
    exact useful_iff.mpr ⟨hc.1 _ hp,hc.2 _ hp⟩
  have hp : Near 1 p (parent H x) := hy ▸ close_box ℓ.width hn (by omega)
  refine ⟨x,by rwa [← ℓ.side],by rw [← ℓ.side]; exact hh.center,?_⟩
  have hv := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (h.positive _)] at hv
  refine le_trans ?_ (cover_paid ℓ C J a₀ w₀ x)
  nlinarith only [hv,h.point hh hm,sq_nonneg (w + patched H ℓ.B G f x - 2*f x)]

theorem level_difference
    (h : Landscape ℓ.b (ℓ.h+ℓ.d) ℓ.σ (summit ℓ A E ℓ.h) f e)
    (hx : accessPoint ℓ A E ℓ.h f e X w)
    (he : expense ℓ.b e (ℓ.h+ℓ.d) ℓ.o ≤ C) :
    (w - levels ℓ.b (summit ℓ A E ℓ.h) f (ℓ.h+ℓ.d) ℓ.o)^2 ≤
      (2 + 2*BoxGrid.price ℓ.b ℓ.σ) * C := by
  obtain ⟨x,_,ht,hx⟩ := hx
  have hh := Inside.refine (h := ℓ.h) ℓ.base_pos
    (joint_trace (useful_iff.mp ht).1 (useful_iff.mp ht).2)
  have hh' := h.one_point hh ℓ.growth
  have hp := single_le_sum (f := e) (fun _ _ => h.positive _) hh.1
  change e x ≤ expense ℓ.b e (ℓ.h+ℓ.d) ℓ.o at hp
  have hq := mul_le_mul_of_nonneg_left he (price_nonneg ℓ.b ℓ.σ)
  nlinarith only [hp,hx,hh',he,hq,sq_nonneg (w +
    levels ℓ.b (summit ℓ A E ℓ.h) f (ℓ.h+ℓ.d) ℓ.o - 2*f x)]

end Mott.Wind.Lines
