module

public import Winding.BridgeSeat

/-! # Propagating the bound from the starting chart to its neighbour -/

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

namespace ChartData
variable (G : ChartData D F α ℓ δ A E J g₀ u₀ z₀) [NeZero (3*H)]
include G

theorem at_root (hh : Shell.clean ℓ A E (Back.loc B H δ D.focus)) :
    linked D J δ ℓ A E (constant ℓ M) :=
  fun _ hv hc => G.resistance (own _ _) hh hv hc

variable {F' : Atlas B.Mark p N M H} {A' E' : Point → Prop} {δ' : Site L}

theorem connect (G' : ChartData D F' α ℓ δ' A' E' J g₀ u₀ z₀)
    (hi : δ' = δ + offset L i (stepSize ℓ))
    (ha : calm ℓ A) (he : calm ℓ E) (ha' : calm ℓ A') (he' : calm ℓ E')
    (hh : linked D J δ ℓ A E C₀) :
    linked D J δ' ℓ A' E' (C₀ + constant ℓ M) := by
  obtain ⟨v,hv,hx,hy⟩ := G.shared_clean G' hi ha he ha' he'
  intro w hw hc
  exact (resistance_triangle _ (realizes D J) _ v _).trans
    (add_le_add (hh _ hv hx) (G'.resistance hv hy hw hc))

end ChartData

end Mott.Wind.Grid
