module

public import Winding.DipoleEdge
public import Winding.BackAccess

/-! # A subcircuit on fixed physical switches -/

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

def live (D : Signal B) (J : Finset B.Mark) :=
  Freeze.circuit D.net J D.c

def setting (D : Signal B) (J : Finset B.Mark) := Freeze.slice J D.c

omit [NeZero L] [Fintype τ] in
theorem real_run (D : Signal B) (J : Finset B.Mark) :
    (live D J).run (setting D J) = D.path := by
  change D.net.run (Freeze.pad J D.c (Freeze.slice J D.c)) = _
  rw [Freeze.pad_slice]
  rfl

omit [NeZero L] [Fintype τ] in
theorem built (D : Signal B) (J : Finset B.Mark) : (live D J).Built :=
  Freeze.circuit_built D.net (B.contacts.built _) J D.c

omit [NeZero L] [Fintype τ] in
theorem realizes (D : Signal B) (J : Finset B.Mark) :
    loop ((live D J).run (setting D J)) D.focus = D.wire := by
  rw [real_run]
  rfl

omit [NeZero L] [Fintype τ] in
theorem path_of_input (D : Signal B) (hj : j ∈ J) (hi : B.Input j v) (c : Toss B.Mark) :
    (live D J).run (Freeze.slice J c) v = D.net.run c v := by
  have hh : D.net.Built := B.contacts.built _
  obtain ⟨_,_,he⟩ := hh.pair j
  change D.net.run (Freeze.pad J D.c (Freeze.slice J c)) v = _
  change v = D.net.left j ∨ v = D.net.right j at hi
  rcases hi with rfl|rfl
  · rw [he.left,he.left,Freeze.pad_in _ _ hj]; rfl
  rw [he.right,he.right,Freeze.pad_in _ _ hj]; rfl

structure Rule (D : Signal B) (J : Finset B.Mark) (δ : Site L)
    (W : Port p n m → ℝ) (f₀ : ↥J → ℝ) : Prop where
  edge : ∀ v ∈ D.wire, ∀ c : Toss J, (live D J).run c v ∈ D.wire →
    D.focus ≠ (live D J).run c v → cushioned 1 δ (B.chart.dest v) →
    |W v - W ((live D J).run c v)| ≤ |signed (live D J) D.wire f₀ v|
  sides : ∀ j ∈ gates (live D J) D.wire,
    |W ((live D J).left j) - W ((live D J).right j)| ≤ 2*|f₀ j|

omit [NeZero L] [Fintype τ] in
theorem dipole (D : Signal B) (J : Finset B.Mark) (δ : Site L)
    (hx : x₀ ∈ D.wire) (hy : y₀ ∈ D.wire) :
    Rule D J δ (Dipole.clipped (live D J) D.wire D.focus x₀ y₀)
      (rooted (live D J) (Dipole.load x₀ y₀) D.focus D.wire) where
  edge _ hv _ hw _ _ := Dipole.edge _ (built D J) (realizes D J) hx hy hv hw
  sides j _ := Dipole.sides _ hx hy _ j

end Mott.Wind.Grid
