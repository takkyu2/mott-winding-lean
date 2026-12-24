module

public import Winding.GridChart

/-! # Uniform resistance between any two clean wires of one physical chart -/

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

def constant (ℓ : Layout H) (M : ℕ) :=
  6 + 4 * (2+2*BoxGrid.price ℓ.b ℓ.σ) * footprint ℓ (Back.span ℓ M)

theorem constant_nonneg (ℓ : Layout H) (M : ℕ) : 0 ≤ constant ℓ M := by
  have := BoxGrid.price_nonneg ℓ.b ℓ.σ
  have := footprint_nonneg ℓ (Back.span ℓ M)
  unfold constant; positivity

theorem absorb {r s a z : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hr : 0 ≤ r) (hh : r ≤ 3 + |z|)
    (he : z^2 ≤ 4 * (s * (a*r))) : r ≤ 6 + 4*s*a := by
  by_cases h : 0 < r
  · have hb : r*2*|z| ≤ r^2 + z^2 := by nlinarith only [sq_nonneg (r-|z|),sq_abs z]
    by_contra! hf
    nlinarith only [he,hb,mul_le_mul_of_nonneg_left hh hr,mul_pos (sub_pos.mpr hf) h]
  exact le_trans (le_of_not_gt h) (by nlinarith [hs,ha,mul_nonneg hs ha])

namespace ChartData
variable (G : ChartData D F α ℓ δ A E J g₀ u₀ z₀) [NeZero (3*H)]
include G

theorem resistance (hv : v ∈ D.wire) (hc : Shell.clean ℓ A E (Back.loc B H δ v))
    (hu : w ∈ D.wire) (hd : Shell.clean ℓ A E (Back.loc B H δ w)) :
    Probe.resistance (live D J) D.wire D.focus v w ≤ constant ℓ M := by
  have hg := G.compare (dipole D J δ hv hu) hv hc hu hd
  rw [Detect.power_eq,← Dipole.ohms _ (built D J) (realizes D J)] at hg
  have hp := BoxGrid.price_nonneg ℓ.b ℓ.σ
  exact absorb (by positivity) (footprint_nonneg _ _) (Shell.res_pos _ _ _ _ _)
    (Dipole.compare _ (built D J) (realizes D J) hv hu) hg

end ChartData

end Mott.Wind.Grid
