module

public import Winding.GuardCircuit

/-! # A guarded test on supports of the physical subcircuit -/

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

def dynamic (D : Signal B) (α : Stamp N M ≃ τ) (ℓ : Layout H)
    (Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H)
    (As : Bridge.Index ℓ.b → Point → Prop) (t : Bridge.Index ℓ.b) :=
  Lines.check D (Fs t) α ℓ (Bridge.origin L ℓ t) (As t)

def demand (D : Signal B) (ℓ : Layout H) (m₁ : ℕ) (As : Bridge.Index ℓ.b → Point → Prop) :=
  ∀ t, Guard.pass ℓ m₁ (rootLoc D ℓ t) (t = 0) (As t)

def pins (p n m : ℕ) := uniformPin (sectionAt (p := p) ((0,0) : Stamp n m))

def mask (D : Signal B) (α : Stamp N M ≃ τ) (ℓ : Layout H) (m₁ : ℕ)
    (Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H)
    (As : Bridge.Index ℓ.b → Point → Prop) :=
  Guard.weight ℓ m₁ (demand D ℓ m₁ As) (rootLoc D ℓ) (dynamic D α ℓ Fs As)
    (fraction H ℓ.b) (pins p n m)

def motionCost (ℓ : Layout H) (m₁ : ℕ) :=
  Guard.cost ℓ.b m₁ (keyCost H ℓ.B) (fraction H ℓ.b)

omit [NeZero (3*H)] in
theorem key_nonneg (H V : ℕ) : 0 ≤ keyCost H V := by
  have := vicinityVolume_pos H
  unfold keyCost
  positivity

omit [NeZero (3*H)] in
theorem motion_nonneg (ℓ : Layout H) (m₁ : ℕ) : 0 ≤ motionCost ℓ m₁ :=
  Guard.cost_pos _ _ (key_nonneg _ _) (fraction_pos ℓ)

omit [NeZero (3*H)] in
theorem valid (D : Signal B) (α : Stamp N M ≃ τ) (ℓ : Layout H) (m₁ : ℕ)
    (Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H) (As : Bridge.Index ℓ.b → Point → Prop) :
    Guard.Valid (pins p n m) (fraction H ℓ.b) (motionCost ℓ m₁) (mask D α ℓ m₁ Fs As) := by
  refine Guard.valid (Ks := fun t => localSet D α ℓ (Bridge.origin L ℓ t))
    ?_ (fun t X => D.key_size _ _ _ _) (key_nonneg _ _) (fraction_pos ℓ) (pin_law _)
  intro t
  refine Guard.local_intro ?_
  intro S T X h h'
  exact restrict_check h fun _ hi => h' _ (mem_inter.mp hi).1 (mem_inter.mp hi).2

end Mott.Wind.Grid
