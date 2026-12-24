module

public import Winding.GridFrozen

/-! # Unfreezing the complementary settings and averaging the new root -/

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

def scores (D : Signal B) (α : Stamp N M ≃ τ) (ℓ : Layout H) (m₁ : ℕ)
    (Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H)
    (As : Bridge.Index ℓ.b → Point → Prop) (J : Finset B.Mark)
    (a : Fin p) (c : Toss B.Mark) :=
  flag (qualifies (D.repin (c,a)) α ℓ m₁ Fs As J)

namespace Prepared
variable (G : Prepared D α ℓ m₁ Fs As J g₀ u₀ z₀)
include G

theorem unfreeze (hk : 0 < K₁) (hv : 0 < v₁) (hv' : v₁ ≤ 1) (a : Fin p) :
    rate ℓ M m₁ K₁ v₁
      ((fair B.Mark).law.eval (scores D α ℓ m₁ Fs As J a))
      ((fair B.Mark).law.eval (hit D (fraction H ℓ.b) v₁)) := by
  rw [← (fair B.Mark).avg_integral J (scores _ _ _ _ _ _ _ _),
    ← (fair B.Mark).avg_integral J (hit _ _ _)]
  refine Guard.balance.average _ (fair B.Mark).total _ _ ?_
  intro c _
  rw [Freeze.resample,Freeze.resample]
  have h := (G.change (c,a)).frozen hk hv hv'
  rw [Weighted.event_flag] at h
  exact h

theorem average (hk : 0 < K₁) (hv : 0 < v₁) (hv' : v₁ ≤ 1) :
    rate ℓ M m₁ K₁ v₁
      ((fair B.Mark).law.eval fun c => (unif (Fin p)).eval fun a => scores D α ℓ m₁ Fs As J a c)
      ((fair B.Mark).law.eval (hit D (fraction H ℓ.b) v₁)) := by
  let R := (fair B.Mark).law.eval (hit D (fraction H ℓ.b) v₁)
  have ht := Guard.balance.average (unif (Fin p)) (unif_total _)
    (fun a => (fair B.Mark).law.eval (scores D α ℓ m₁ Fs As J a)) (fun _ => R)
    (fun a _ => G.unfreeze hk hv hv' a)
  rw [Weighted.const_eval _ (unif_total _)] at ht
  rw [Weighted.eval_swap]
  exact ht

end Prepared

end Mott.Wind.Grid
