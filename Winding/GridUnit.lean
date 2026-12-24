module

public import Winding.GridAverage

/-! # A successful geometric test forces unit weight at many roots -/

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

def good (D : Signal B) (garden : Garden H L) (α : Stamp N M ≃ τ) (ℓ : Layout H)
    (Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H)
    (As : Bridge.Index ℓ.b → Point → Prop) :=
  belt B garden α D.aligned ℓ D.axis D.root D.c ∧
  (∀ t, Plots.Tame ℓ (As t)) ∧ ∀ t, Plots.Tame ℓ (fields D α ℓ Fs As t)

omit [NeZero (3*H)] in
theorem mask_one (ha : ∀ t, Plots.Tame ℓ (As t)) (he : ∀ t, Plots.Tame ℓ (fields D α ℓ Fs As t))
    (hh : sheltered D ℓ m₁ As (fields D α ℓ Fs As))
    (ht : 6*fraction H ℓ.b ≤ netCharge (pins p n m) D.wire) :
    mask D α ℓ m₁ Fs As D.wire = 1 := by
  refine Guard.unit (fraction_pos ℓ) ?_ ht ?_
  · intro t
    exact Guard.full.pass ⟨ha t,fun h => by subst t; exact hh.1.1,(hh.2 t).1⟩
  intro t
  exact ⟨he t,fun h => by subst t; exact hh.1.2,(hh.2 t).2⟩

namespace Prepared
variable (G : Prepared D α ℓ m₁ Fs As J g₀ u₀ z₀)
include G

theorem counts (h : good D garden α ℓ Fs As) :
    6*fraction H ℓ.b*p ≤ ((roots D ℓ m₁ As (fields D α ℓ Fs As)).card:ℝ) :=
  root_fraction G.volume (G.chart 0) h.2.1 h.2.2 G.lower G.enough

theorem qualifies_at (h : good D garden α ℓ Fs As)
    (hh : a ∈ roots D ℓ m₁ As (fields D α ℓ Fs As)) :
    qualifies (rootedAt D a) α ℓ m₁ Fs As J := by
  obtain ⟨hr,hs⟩ := of_root hh
  have ht : 6*fraction H ℓ.b ≤ netCharge (pins p n m) (rootedAt D a).wire := by
    rw [hr]
    exact mass (G.counts h)
  have hf : fields (rootedAt D a) α ℓ Fs As = fields D α ℓ Fs As := by
    funext t
    unfold fields
    rw [hr]
    rfl
  refine ⟨mask_one h.2.1 (by rw [hf]; exact h.2.2) (by rwa [hf]) ht,ht,?_⟩
  rw [hr]
  exact power D hr G.first.symm.subset G.climb G.base (G.area 0).zone (G.area 0).order h.1

end Prepared

end Mott.Wind.Grid
