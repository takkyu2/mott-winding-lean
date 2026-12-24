module

public import Winding.GridExact

/-! # The local decay estimate at every assigned high switch -/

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

def attenuation (ℓ : Layout H) (M : ℕ) :=
  Shell.accessCost ℓ.b ℓ.σ * footprint ℓ (Back.span ℓ M)

theorem attenuation_nonneg (ℓ : Layout H) (M : ℕ) : 0 ≤ attenuation ℓ M :=
  mul_nonneg (Shell.accessCost_pos _ _).le (footprint_nonneg _ _)


namespace ChartData
variable (G : ChartData D F α ℓ δ A E J g₀ u₀ z₀) [NeZero (3*H)]
include G

set_option maxHeartbeats 900000 in
theorem damp (hp : Shell.RoomAt ℓ A E (point B H δ J j₀) k₁)
    (hf : ¬Near (ℓ.b^(460*k₁)+1) (point B H δ J j₀) (Back.loc B H δ D.focus))
    (hj : j₀ ∈ gates (live D J) D.wire) :
    Shell.damped (live D J) (seamLoad D) (setting D J) (Back.loc B H δ) D.focus D.wire
      j₀ ℓ.b k₁ (attenuation ℓ M) := by
  have hh := hp.wide
  have hk := hp.floor
  have hW := gauge_rule D J δ
  have ht : Back.loc B H δ ((live D J).run (setting D J) ((live D J).left j₀)) =
      point B H δ J j₀ := congrFun (address D H δ J) j₀
  have he := localized (ℓ := ℓ) (k := k₁) (by omega) (by omega) (point B H δ J j₀)
    (Back.span ℓ M) (gates (live D J) D.wire) (point B H δ J) (currentAt D J)
  rw [Shell.damped,Shell.energyNear,address,attenuation,mul_assoc (Shell.accessCost _ _)]
  refine Shell.at_gate _ _ (w₀ := gaugeAt D δ) (built D J) (realizes D J) hp G.climb
    (G.land hW) he hj ht (edges D J δ G.climb G.base hp) (shared D J δ H)
    (fun h => hf (h.mono (Nat.le_succ _)))
    (fun v _ => exact_step D J v G.climb G.base hp hf) (tied D J δ) ?_
  intro v hv hn hc
  have hs := buffer (s := B.chart.site v) G.climb G.base hp hn
  have he' : D.focus ≠ v := by rintro rfl; exact hf (hn.mono (Nat.le_succ _))
  rw [← adjusted_at D J he' (hs.mono (by decide))]
  exact G.access hW hv hc

end ChartData

end Mott.Wind.Grid
