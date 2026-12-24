module

public import Winding.BridgeWalk

/-! # From the chart containing the root to all the translated charts -/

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

def rootLoc (D : Signal B) (ℓ : Layout H) (t : Bridge.Index ℓ.b) :=
  Back.loc B H (Bridge.origin L ℓ t) D.focus

def interior (D : Signal B) (ℓ : Layout H) (As Es : Bridge.Index ℓ.b → Point → Prop) (m : ℕ) :=
  Shell.clean ℓ (As 0) (Es 0) (rootLoc D ℓ 0) ∧
    ∀ t, rootLoc D ℓ t ∈ ℓ.blocks → Shell.away ℓ (As t) (Es t) m (rootLoc D ℓ t)

def radiusCost (ℓ : Layout H) (M : ℕ) :=
  ((Bridge.depth ℓ.b:ℝ)+1)*constant ℓ M

omit [NeZero (3*H)] in
theorem radiusCost_nonneg (ℓ : Layout H) (M : ℕ) : 0 ≤ radiusCost ℓ M :=
  mul_nonneg (by positivity) (constant_nonneg _ _)

variable (G : ∀ t, ChartData D (Fs t) α ℓ (Bridge.origin L ℓ t) (As t) (Es t) J g₀ u₀ z₀)
  (ha : ∀ t, calm ℓ (As t)) (he : ∀ t, calm ℓ (Es t))
  (hr : interior D ℓ As Es m₁)
include G ha he hr

theorem connect_all (t : Bridge.Index ℓ.b) :
    linked D J (Bridge.origin L ℓ t) ℓ (As t) (Es t) (radiusCost ℓ M) := by
  obtain ⟨f,hf⟩ := Bridge.walk L ℓ t
  have hh (i : ℕ) (hi : i ≤ Bridge.length t) :
      linked D J (Bridge.origin L ℓ (f i)) ℓ (As (f i)) (Es (f i))
        (((i:ℝ)+1)*constant ℓ M) := by
    induction i with
    | zero =>
      rw [hf.start,Nat.cast_zero,zero_add,one_mul]
      exact (G 0).at_root hr.1
    | succ i ih =>
      obtain ⟨j,hj⟩ := hf.step i hi
      rw [Nat.cast_succ,add_mul (_+1:ℝ) 1,one_mul]
      exact (G _).connect (G _) hj (ha _) (he _) (ha _) (he _) (ih (Nat.le_of_succ_le hi))
  have h₀ := hh _ le_rfl
  rw [hf.finish] at h₀
  intro v hv hx
  exact (h₀ v hv hx).trans (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr (Bridge.length_bound t)) le_rfl) (constant_nonneg _ _))

end Mott.Wind.Grid
