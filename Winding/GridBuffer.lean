module

public import Winding.GridResistance

/-! # Fitting the exact part of the winding charge inside an assigned window -/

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

omit [NeZero L] in
theorem far (hc : Climb ℓ g₀ u₀ z₀ L) (hm : 8192 ≤ m₁)
    (hw : Shell.away ℓ A E m₁ x) (hk : Shell.assigned ℓ A E m₁ k₁ X) (hn : m₁ ≠ k₁) :
    ¬Near (ℓ.b^(460*k₁)+1) X x := by
  have hl := lt_of_le_of_ne hk.1 hn
  intro he
  have ht : ℓ.b^(460*k₁)+1+Shell.radius ℓ.b 32 k₁ ≤ Shell.radius ℓ.b 500 k₁ := by
    have hh := Nat.pow_le_pow_right ℓ.base_pos (show 32*k₁ ≤ 460*k₁ by omega)
    have := pow_pos ℓ.base_pos (32*k₁)
    exact le_trans (b := 4*ℓ.b^(460*k₁)) (by unfold Shell.radius; omega)
      (Shell.boost (by have := hc.radix.wide; omega) (by omega))
  rcases hk.2.2.2.2.resolve_left hn with ha|ha
  · exact hw.1 k₁ hl hk.2.1.le (ha.1.move he.symm ht)
  exact hw.2 k₁ hl hk.2.1.le (ha.1.move he.symm ht)

omit [NeZero L] [Fintype τ] in
theorem shared (D : Signal B) (J : Finset B.Mark) (δ : Site L) (H : ℕ) :
    Shell.shared (live D J) (setting D J) (Back.loc B H δ) := by
  intro i
  have he : B.chart.dest ((live D J).left i) = B.chart.dest ((live D J).right i) :=
    B.contacts.meeting i.val
  rw [Back.loc,Back.loc,physical,physical,he]

omit [NeZero L] [Fintype τ] in
theorem tied (D : Signal B) (J : Finset B.Mark) (δ : Site L) (i : ↥J) :
    gaugeAt D δ ((live D J).run (setting D J) ((live D J).left i)) =
      gaugeAt D δ ((live D J).run (setting D J) ((live D J).right i)) := by
  have he : B.chart.dest ((live D J).left i) = B.chart.dest ((live D J).right i) :=
    B.contacts.meeting i.val
  rw [gaugeAt,gaugeAt,physical,physical,he]

omit [NeZero L] in
theorem buffer (hc : Climb ℓ g₀ u₀ z₀ L) (ho : ℓ.o = fun _ => 2)
    (hp : Shell.RoomAt ℓ A E X k₁) (hs : Near (ℓ.b^(460*k₁)) X (Plots.home H δ s)) :
    cushioned 2 δ s := by
  have hh := hp.cover (mem_ball.mpr (hs.mono
    (Nat.pow_le_pow_right ℓ.base_pos (by omega : 460*k₁ ≤ 15*32*k₁))))
  have hw : coords (s-δ) ∈ ℓ.plot := Layout.plot_bottom.mpr hh
  intro j
  have ht := cube_mem.mp hw j
  simp only [ho,coords] at ht
  have := ℓ.side_pos ℓ.d
  have := hc.short
  omega

end Mott.Wind.Grid
