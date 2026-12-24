module

public import Winding.GridGauge

/-! # A nonzero signed current always identifies an active physical input -/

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

omit [NeZero L] [Fintype τ] in
theorem branch (D : Signal B) (f₀ : ↥J → ℝ) (v : Port p n m) :
    signed (live D J) D.wire f₀ v = 0 ∨
    ∃ i ∈ gates (live D J) D.wire, B.Input i.val v ∧
      |signed (live D J) D.wire f₀ v| = |f₀ i| := by
  by_cases h : ∃ i : ↥J, B.Input i.val v
  · obtain ⟨i,hi⟩ := h
    change v = (live D J).left i ∨ v = (live D J).right i at hi
    by_cases hg : i ∈ gates (live D J) D.wire
    · refine .inr ⟨i,hg,hi,?_⟩
      rcases hi with rfl|rfl
      · rw [signed_left _ (built D J),ite_eq_left hg]
      rw [signed_right _ (built D J),ite_eq_left hg,abs_neg]
    left
    rcases hi with rfl|rfl
    · rw [signed_left _ (built D J),ite_eq_right hg]
    rw [signed_right _ (built D J),ite_eq_right hg]
  exact .inl (signed_other _ _ _ (fun i h' => h ⟨i,.inl h'⟩) (fun i h' => h ⟨i,.inr h'⟩))

omit [NeZero L] [Fintype τ] in
theorem later (D : Signal B) (ht : v.1 ≠ terminal n m) : D.focus ≠ D.path v := by
  rw [path,net,Contacts.circuit_run]
  intro h
  have he : (0,0) = tick n m v.1 := congrArg Prod.fst h
  have hi := congrArg serial he
  rw [serial_tick ht,serial_zero] at hi
  omega

omit [NeZero L] [Fintype τ] in
theorem Rule.advance (E : Rule D J δ W f₀) (hv : v ∈ D.wire)
    (ht : v.1 ≠ terminal n m) (hs : cushioned 1 δ (B.chart.dest v)) :
    |W v - W (D.path v)| ≤ |signed (live D J) D.wire f₀ v| := by
  have he := E.edge v hv (setting D J)
  rw [real_run] at he
  exact he (D.forward hv) (later D ht) hs

end Mott.Wind.Grid
