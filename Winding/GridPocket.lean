module

public import Winding.GridPlace

/-! # The static union of short first-row rails supplies both voltage comparisons -/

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

def chosen (D : Signal B) (α : Stamp N M ≃ τ) (H V : ℕ) :=
  univ.biUnion fun s => D.links α H V s

omit [NeZero L] in
theorem covers (D : Signal B) (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :
    D.links α H V s ⊆ chosen D α H V :=
  fun _ hj => mem_biUnion.mpr ⟨s,mem_univ _,hj⟩

theorem Rule.meters (E : Rule D J δ W f₀) (hc : Climb ℓ g₀ u₀ z₀ L)
    (ho : ℓ.o = fun _ => 2) (hz : ℓ.zoned L) (hJ : chosen D α H ℓ.B ⊆ J) :
    localMeter D α ℓ δ W (Lines.pile (gates (live D J) D.wire) (point B H δ J) f₀ H) := by
  intro x hx
  refine E.meter ((covers _ _ _ _ _).trans hJ) (Real.sqrt_nonneg _) ?_
  intro j hj hi
  exact local_bound hc ho hz (Layout.plot_bottom.mp hx) (R := 64) (by decide)
    hj (D.links_near hi) _

theorem Rule.watches (E : Rule D J δ W f₀) (hc : Climb ℓ g₀ u₀ z₀ L)
    (ho : ℓ.o = fun _ => 2) (hz : ℓ.zoned L) (A : Point → Prop) :
    Back.watched D δ ℓ A W (gates (live D J) D.wire) (point B H δ J) f₀ := by
  intro X hx
  refine ⟨Real.sqrt_nonneg _,?_⟩
  intro v hv ht hs hd
  refine (E.advance hv ht hs).trans ?_
  rcases branch D f₀ v with he|⟨i,hi,hh,he⟩
  · rw [he,abs_zero,Back.fee]
    split
    · exact Real.sqrt_nonneg _
    exact le_rfl
  rw [he,Back.fee,ite_eq_left (show ∃ j, B.Input j v from ⟨_,hh⟩)]
  rw [arrival hh] at hd
  exact local_bound hc ho hz hx.1 (R := 63) (by decide) hi hd _

end Mott.Wind.Grid
