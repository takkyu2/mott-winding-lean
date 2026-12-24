module

public import Winding.GridCap

/-! # Resistance-weighted winding gradients across a single physical chart -/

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

def cost (ℓ : Layout H) (M m : ℕ) (C : ℝ) :=
  Shell.priceAt ℓ.b m (limit H ℓ.B) (attenuation ℓ M) (priceR ℓ C)

theorem cost_nonneg (ℓ : Layout H) (M m : ℕ) (hC : 0 ≤ C₀) : 0 ≤ cost ℓ M m C₀ :=
  Shell.priceAt_pos _ _ _ (attenuation_nonneg _ _) (priceR_nonneg _ hC)

open scoped Classical in
def centre (D : Signal B) (J : Finset B.Mark) (δ : Site L) (ℓ : Layout H) :=
  (gates (live D J) D.wire).filter fun i => Shell.central ℓ (point B H δ J i)


namespace ChartData
variable (G : ChartData D F α ℓ δ A E J g₀ u₀ z₀) [NeZero (3*H)]
include G

set_option maxHeartbeats 900000 in
theorem pay (ha : calm ℓ A) (he : calm ℓ E)
    (hm : 8192 ≤ m₁) (hn : m₁ < ℓ.n)
    (hw : Back.loc B H δ D.focus ∈ ℓ.blocks → Shell.away ℓ A E m₁ (Back.loc B H δ D.focus))
    (hC : 0 ≤ C₀) (hr : linked D J δ ℓ A E C₀) :
    ∑ j ∈ centre D J δ ℓ, Shell.load (live D J) (seamLoad D) D.wire D.focus j ≤
      cost ℓ M m₁ C₀ * Detect.powerAt (live D J) (seamLoad D) D.focus D.wire := by
  classical
  have hi : centre D J δ ℓ ⊆ gates (live D J) D.wire := filter_subset _ _
  refine Shell.fixed_chart _ _ G.climb ha he hm hn (capacity G.pocket.subset ℓ.width δ)
    hi (attenuation_nonneg _ _) (priceR_nonneg _ hC) ?_ ?_
  · intro j hj k h
    rw [address] at h
    exact G.cap (Shell.room_of_scale G.climb ha he hm (mem_filter.mp hj).2 h) hC hr (hi hj)
  intro j hj k h h'
  rw [address] at h
  have hp := Shell.room_of_scale G.climb ha he hm (mem_filter.mp hj).2 h
  refine G.damp hp ?_ (hi hj)
  intro h₀
  have ht : ℓ.b^(460*k)+1 ≤ Shell.window ℓ.b 32 k := by
    have := hp.wide
    have := hp.floor
    have := pow_pos ℓ.base_pos (460*k)
    exact le_trans (b := 4*ℓ.b^(460*k)) (by omega) (Shell.boost (by omega) (by omega))
  exact far G.climb hm (hw (hp.cover (mem_ball.mpr (h₀.mono ht)))) h h' h₀

end ChartData

end Mott.Wind.Grid
