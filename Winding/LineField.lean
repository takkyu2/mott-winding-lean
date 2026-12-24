module

public import Winding.StarRelay

/-! # Local voltage rules on microscopic wires -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Lines
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal
variable {D D' : Signal B}
variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}

/-- Bounds on the full fine calendar. A switch with only one input in the
    support is permitted. For the crossed route both ends must be present. -/
structure Meter (B : Book τ L K n m p d) (π : Reel p n m) (U : Finset (Port p n m))
    (W : Port p n m → ℝ) (δ : Site L) (J : Finset B.Mark) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  idle : ∀ l a, l ≠ terminal n m → valid (B := B) δ a →
    (∀ j, ¬ B.Input j (markPort π l a)) → markPort π l a ∈ U →
    markPort π (tick n m l) a ∈ U ∧ W (markPort π (tick n m l) a) = W (markPort π l a)
  step : ∀ j ∈ J, ∀ v, B.Input j v → ∀ c, ∀ b, (B.path j).a ≠ terminal n m →
    B.contacts.flip c v = markPort π (B.path j).a b → valid (B := B) δ b → v ∈ U →
    markPort π (tick n m (B.path j).a) b ∈ U →
    |W v - W (markPort π (tick n m (B.path j).a) b)| ≤ ρ
  pair : ∀ j ∈ J, ∀ v w, B.Input j v → B.Input j w → v ∈ U → w ∈ U → |W v - W w| ≤ 2*ρ

def read (π : Reel p n m) (W : Port p n m → ℝ) (l : Stamp n m) (a : Fin p) :=
  W (markPort π l a)
def desk (B : Book τ L K n m p d) (π : Reel p n m) (W : Port p n m → ℝ)
    (α : Stamp N M ≃ τ) (h : Stamp N M) (a : Fin p) := read π W (opening B α h) a

omit [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem Meter.flight (E : Meter B π U W δ J ρ) (ht : serial l ≤ serial l')
    (ha : valid (B := B) δ a) (hh : markPort π l a ∈ U)
    (hf : ∀ u, serial l ≤ serial u → serial u < serial l' → ∀ j,
      ¬B.Input j (markPort π u a)) :
    markPort π l' a ∈ U ∧ read π W l' a = read π W l a := by
  refine interval_induction (A := fun u => markPort π u a ∈ U ∧ read π W u a = read π W l a)
    ht ⟨hh,rfl⟩ ?_
  intro u hl hu ih
  have hi := E.idle u a (serial_bound hu) ha (hf u hl hu) ih.1
  exact ⟨hi.1,hi.2.trans ih.2⟩

omit [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem Meter.enter (E : Meter B D.π U W δ J ρ) (ho : Ordered B α)
    (ha : valid (B := B) δ a) (hh : markPort D.π (0,0) a ∈ U) :
    markPort D.π (opening B α (0,0)) a ∈ U ∧
    desk B D.π W α (0,0) a = read D.π W (0,0) a := by
  refine E.flight (by rw [serial_zero]; exact Nat.zero_le _) ha hh ?_
  intro u _ hu j hi
  have ht : u = (B.path j).a := (B.input_iff.mp hi).1
  rw [ht] at hu
  have hf := ho.later hu
  rw [serial_zero] at hf
  omega

omit [NeZero L] [Fintype τ] in
theorem Meter.before (E : Meter B D.π U W δ J ρ) (ha : valid (B := B) δ a)
    (hh : markPort D.π (opening B α h) a ∈ U) (hi : InputOf (D.board α) j (h,a)) :
    markPort D.π (B.path j).a a ∈ U ∧ read D.π W (B.path j).a a = desk B D.π W α h a := by
  obtain ⟨hj,hj'⟩ := D.fine_input hi
  have h₁ : (B.path j).a.1 = (opening B α h).1 := by rw [gate_stamp B α,hj]
  refine E.flight (opens_before _ _ h₁.symm rfl) ha hh ?_
  intro u hl hu
  exact D.only hj' (le_antisymm (h₁.trans_le (layer_le_of_serial hl))
    (layer_le_of_serial hu.le)) (ne_of_gt hu)

end Mott.Wind.Lines
