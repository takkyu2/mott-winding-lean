module

public import Winding.GridPrepared
public import Winding.FrozenGap

/-! # Resampling inside the first row leaves the subcircuit unchanged -/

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

omit [NeZero (3*H)] [NeZero L] [Fintype τ] in
theorem same_live (D : Signal B) (J : Finset B.Mark) (b : Toss ↥J) (a : Fin p) :
    live D J = live (D.repin (Freeze.pad J D.c b,a)) J := by
  have h := Freeze.pad_apart J D.c b
  have he : (fun x => D.net.run (Freeze.pad J D.c x)) =
      (fun x => D.net.run (Freeze.pad J (Freeze.pad J D.c b) x)) :=
    funext fun x => congrArg D.net.run (Freeze.pad_same h x)
  change Freeze.circuit D.net J D.c = Freeze.circuit D.net J (Freeze.pad J D.c b)
  unfold Freeze.circuit
  congr

def qualifies (D : Signal B) (α : Stamp N M ≃ τ) (ℓ : Layout H) (m₁ : ℕ)
    (Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H)
    (As : Bridge.Index ℓ.b → Point → Prop) (J : Finset B.Mark) :=
  Guard.prime (live D J) (seamLoad D) (pins p n m) (fraction H ℓ.b) (factor ℓ)
    (L:ℝ) D.focus (mask D α ℓ m₁ Fs As) D.wire

def rate (ℓ : Layout H) (M m₁ : ℕ) (K₁ v₁ : ℝ) :=
  Guard.balance (fraction H ℓ.b) (factor ℓ) (motionCost ℓ m₁) (budget ℓ M m₁) K₁ v₁

omit [NeZero (3*H)] in
theorem rate.mono {e e' w w' : ℝ} (h : rate ℓ M m₁ K₁ v₁ e w) (hk : 0 < K₁)
    (hv : 0 < v₁) (he : e' ≤ e) (hw : w ≤ w') : rate ℓ M m₁ K₁ v₁ e' w' :=
  Guard.balance.mono h (fraction_pos ℓ) (factor_pos ℓ) hk hv he hw

theorem Prepared.bill_pad (G : Prepared D α ℓ m₁ Fs As J g₀ u₀ z₀)
    (b : Toss ↥J) (hv : mask D α ℓ m₁ Fs As (loop ((live D J).run b) D.focus) ≠ 0) :
    Detect.billAt (live D J) (seamLoad D) D.focus (loop ((live D J).run b) D.focus) ≤
      budget ℓ M m₁ * Detect.powerAt (live D J) (seamLoad D) D.focus (loop ((live D J).run b) D.focus) := by
  have hh := (G.change (Freeze.pad J D.c b,D.root)).expense hv
  rw [← same_live] at hh
  exact hh

end Mott.Wind.Grid
