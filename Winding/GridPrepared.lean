module

public import Winding.GridGuard

/-! # The static geometry survives all settings and choices of the root -/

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
variable {ξ v₁ K₁ : ℝ} {garden : Garden H L} {c : Toss B.Mark} {b₁ : Toss ↥J}
  {Ts : Bridge.Index ℓ.b → Finset (Port p n m) → Point → Prop}

def fields (D : Signal B) (α : Stamp N M ≃ τ) (ℓ : Layout H)
    (Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H)
    (As : Bridge.Index ℓ.b → Point → Prop) (t : Bridge.Index ℓ.b) :=
  dynamic D α ℓ Fs As t D.wire

structure Prepared (D : Signal B) (α : Stamp N M ≃ τ) (ℓ : Layout H) (m₁ : ℕ)
    (Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H)
    (As : Bridge.Index ℓ.b → Point → Prop) (J : Finset B.Mark) (g₀ u₀ z₀ : ℕ) : Prop where
  climb : Climb ℓ g₀ u₀ z₀ L
  base : ℓ.o = fun _ => 2
  volume : p = L^3
  first : J = chosen D α H ℓ.B
  lower : 8192 ≤ m₁
  upper : m₁ < ℓ.n
  enough : Bridge.enough H ℓ.b m₁
  area : ∀ t, Back.Area D (Fs t) α ℓ (Bridge.origin L ℓ t) (As t)

namespace Prepared
variable (G : Prepared D α ℓ m₁ Fs As J g₀ u₀ z₀)
include G

omit [NeZero (3*H)] in
theorem change (ω : Test B) : Prepared (D.repin ω) α ℓ m₁ Fs As J g₀ u₀ z₀ := by
  refine ⟨G.climb,G.base,G.volume,G.first,G.lower,G.upper,G.enough,fun t => ?_⟩
  have h := G.area t
  exact ⟨⟨h.order,h.zone,h.exponent,h.machine,h.name,h.sound,h.names⟩,h.space,h.regular⟩

omit [NeZero (3*H)] in
theorem chart (t : Bridge.Index ℓ.b) :
    ChartData D (Fs t) α ℓ (Bridge.origin L ℓ t) (As t) (fields D α ℓ Fs As t) J g₀ u₀ z₀ :=
  ⟨G.area t,G.climb,G.base,G.first,provides_check _ _ _ _ _ _⟩

theorem expense (hv : mask D α ℓ m₁ Fs As D.wire ≠ 0) :
    Detect.billAt (live D J) (seamLoad D) D.focus D.wire ≤
      budget ℓ M m₁ * Detect.powerAt (live D J) (seamLoad D) D.focus D.wire := by
  obtain ⟨ha,he⟩ := Guard.active hv
  refine bill G.chart (fun t => (ha t).1) (fun t => (he t).1) ?_ G.lower G.upper
  exact ⟨⟨(ha 0).2.1 rfl,(he 0).2.1 rfl⟩,fun t h => ⟨(ha t).2.2 h,(he t).2.2 h⟩⟩

end Prepared

end Mott.Wind.Grid
