module

public import Winding.GridCapacity

/-! # Passing the two physical comparisons through a common chart -/

@[expose] public section
noncomputable section
open Finset Equiv Filter
namespace Mott.Wind.Grid
set_option synthInstance.maxSize 2048

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal Lines
variable {D D' : Signal B}
variable {T V k₀ a₀ q₀ r₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable {F : Atlas B.Mark p N M H} {A : Point → Prop}
open Probe
variable {J₀ : Finset B.Mark} {j₀ : ↥J} {f₀ : ↥J → ℝ} {x₀ y₀ : Port p n m}
variable {g₀ u₀ z₀ : ℕ}
open Passage
variable {E : Point → Prop} {k₁ m₁ : ℕ} {C₀ D₀ : ℝ}

structure ChartData (D : Signal B) (F : Atlas B.Mark p N M H) (α : Stamp N M ≃ τ)
    (ℓ : Layout H) (δ : Site L) (A E : Point → Prop) (J : Finset B.Mark)
    (g₀ u₀ z₀ : ℕ) : Prop extends Back.Area D F α ℓ δ A where
  climb : Climb ℓ g₀ u₀ z₀ L
  base : ℓ.o = fun _ => 2
  pocket : J = chosen D α H ℓ.B
  records : provides D F α ℓ δ A E

namespace ChartData
variable (G : ChartData D F α ℓ δ A E J g₀ u₀ z₀) [NeZero (3*H)]
include G

theorem land (hw : Rule D J δ W f₀) :
    Landscape ℓ.b (ℓ.h+ℓ.d) ℓ.σ (Shell.summit ℓ A E ℓ.h)
      (Back.patch D F ℓ W)
      (Back.chargeAt ℓ M (gates (live D J) D.wire) (point B H δ J) f₀) :=
  Lines.priced (G.toDistrict.terrain G.records
    (hw.meters G.climb G.base G.zone G.pocket.symm.subset)
    (fun _ => Lines.fuel_pos _ _ _ _ _)) _

theorem access (hw : Rule D J δ W f₀)
    (hv : v ∈ D.wire) (hc : Shell.clean ℓ A E (Back.loc B H δ v)) :
    Shell.accessPoint ℓ A E ℓ.h (Back.patch D F ℓ W)
      (Back.chargeAt ℓ M (gates (live D J) D.wire) (point B H δ J) f₀)
      (Back.loc B H δ v) (W v) :=
  G.toArea.access G.records (hw.watches G.climb G.base G.zone A)
    (hw.meters G.climb G.base G.zone G.pocket.symm.subset) hc hv

theorem compare (hw : Rule D J δ W f₀)
    (hv : v ∈ D.wire) (hc : Shell.clean ℓ A E (Back.loc B H δ v))
    (hu : w ∈ D.wire) (hd : Shell.clean ℓ A E (Back.loc B H δ w)) :
    (W v - W w)^2 ≤
      4 * ((2+2*BoxGrid.price ℓ.b ℓ.σ) *
        (footprint ℓ (Back.span ℓ M) * halfNorm (live D J) f₀ D.wire)) := by
  have hh := G.land hw
  have he := price_total ℓ (Back.span ℓ M) (gates (live D J) D.wire) (point B H δ J) f₀
    (tiles (ℓ.b^(ℓ.h+ℓ.d)) ℓ.o)
  have h₁ := level_difference hh (G.access hw hv hc) he
  have h₂ := level_difference hh (G.access hw hu hd) he
  change _ ≤ 4 * ((2+2*BoxGrid.price ℓ.b ℓ.σ) *
    (footprint ℓ (Back.span ℓ M) * ∑ j ∈ gates (live D J) D.wire, f₀ j ^ 2))
  let r := levels ℓ.b (Shell.summit ℓ A E ℓ.h) (Back.patch D F ℓ W) (ℓ.h+ℓ.d) ℓ.o
  nlinarith only [h₁,h₂,sq_nonneg (W v + W w - 2*r)]

end ChartData

end Mott.Wind.Grid
