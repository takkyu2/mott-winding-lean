module

public import Winding.BridgeRepin

/-! # The fraction of time-zero labels supplied by the overlap construction -/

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
variable {Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H}
  {As Es : Bridge.Index ℓ.b → Point → Prop}
  {t₁ t₂ : Bridge.Index ℓ.b}
variable [NeZero (3*H)]

def fraction (H b : ℕ) := 1 / (24 * (Bridge.factor H b:ℝ))

omit [NeZero (3*H)] in
theorem fraction_pos (ℓ : Layout H) : 0 < fraction H ℓ.b := by
  have := ℓ.base_pos
  have := ℓ.width
  unfold fraction Bridge.factor chartCount
  positivity

omit [NeZero (3*H)] in
theorem root_fraction (hp : p = L^3)
    (G : ChartData D (Fs 0) α ℓ (Bridge.origin L ℓ 0) (As 0) (Es 0) J g₀ u₀ z₀)
    (ha : ∀ t, Plots.Tame ℓ (As t)) (he : ∀ t, Plots.Tame ℓ (Es t))
    (hm : 8192 ≤ m₁) (h₀ : Bridge.enough H ℓ.b m₁) :
    6*fraction H ℓ.b*p ≤ ((roots D ℓ m₁ As Es).card:ℝ) := by
  have hf : 0 < (Bridge.factor H ℓ.b:ℝ) := by
    have := ℓ.base_pos
    have := ℓ.width
    unfold Bridge.factor chartCount
    positivity
  have hr : (p:ℝ) ≤ 4*(Bridge.factor H ℓ.b:ℝ)*(roots D ℓ m₁ As Es).card := by
    exact_mod_cast hp.trans_le (root_count G ha he hm h₀)
  rw [fraction,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hr]

omit [NeZero (3*H)] [Fintype τ] in
theorem mass {ξ : ℝ} (hh : 6*ξ*p ≤ ((roots D ℓ m₁ As Es).card:ℝ)) :
    6*ξ ≤ netCharge (uniformPin (sectionAt (0,0))) D.wire := by
  rw [uniform_size,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p) : (0:ℝ) < p)]
  exact hh.trans (Nat.cast_le.mpr (card_le_card fun _ hx =>
    (Recorder.mem_section _ _ _).mpr (root_mem hx)))

end Mott.Wind.Grid
