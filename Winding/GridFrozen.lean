module

public import Winding.GridResample

/-! # The guarded winding bound on a single partially frozen film -/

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

def hit (D : Signal B) (ξ v₁ : ℝ) (c : Toss B.Mark) :=
  successAt B D.axis ξ v₁ (B.contacts.replace c D.π)

omit [NeZero (3*H)] [NeZero L] [Fintype τ] in
theorem hit_le (D : Signal B) (J : Finset B.Mark) (ξ v₁ : ℝ) :
    Detect.probability (live D J) (seamLoad D) (pins p n m) ξ v₁ L ≤
      (fair J).law.eval (fun b => hit D ξ v₁ (Freeze.pad J D.c b)) := by
  refine (Detect.hit_le (live D J) (seamLoad D) (sectionAt (0,0)) ξ v₁ L).trans_eq ?_
  rw [Weighted.event_flag]
  refine Weighted.eval_congr _ fun b _ => ?_
  rw [hit,successAt,← B.contacts.circuit_run]
  rfl

theorem Prepared.frozen (G : Prepared D α ℓ m₁ Fs As J g₀ u₀ z₀)
    (hk : 0 < K₁) (hv : 0 < v₁) (hv' : v₁ ≤ 1) :
    rate ℓ M m₁ K₁ v₁
      ((fair J).law.event fun b => qualifies (D.repin (Freeze.pad J D.c b,D.root)) α ℓ m₁ Fs As J)
      ((fair J).law.eval fun b => hit D (fraction H ℓ.b) v₁ (Freeze.pad J D.c b)) := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine rate.mono ?_ hk hv le_rfl (hit_le D J _ _)
  refine Guard.circuit (live D J) (seamLoad D) (built D J) (valid D α ℓ m₁ Fs As)
    (pin_law _) (fraction_pos ℓ) hL (factor_pos ℓ) hk hv hv' (budget_nonneg ℓ M m₁)
    G.bill_pad _ ?_
  intro b h
  unfold qualifies at h
  rw [← same_live] at h
  exact h

end Mott.Wind.Grid
