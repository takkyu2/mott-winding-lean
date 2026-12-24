module

public import Winding.GridMeter

/-! # Physical locations of the retained switches and payment by nearby blocks -/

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

def point (B : Book τ L K n m p d) (H : ℕ) (δ : Site L) (J : Finset B.Mark) (i : ↥J) :=
  Plots.home H δ (B.path i.val).y

omit [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem arrival (hi : B.Input j v) : B.chart.dest v = (B.path j).y :=
  B.launch_dest j (B.input_iff.mp hi).1 (B.input_iff.mp hi).2

omit [NeZero L] [Fintype τ] in
theorem address (D : Signal B) (H : ℕ) (δ : Site L) (J : Finset B.Mark) :
    Shell.address (live D J) (setting D J) (Back.loc B H δ) = point B H δ J := by
  funext i
  rw [Shell.address,Back.loc,physical,arrival (v := (live D J).left i) (j := i.val) (.inl rfl)]
  rfl

theorem inner (hc : Climb ℓ g₀ u₀ z₀ L) (ho : ℓ.o = fun _ => 2)
    (hz : ℓ.zoned L) (hx : X ∈ ℓ.blocks) (δ : Site L) :
    cushioned (16*H) δ (Lines.origin H δ X) ∧ Plots.home H δ (Lines.origin H δ X) = X := by
  have ht : corner H X ∈ ℓ.plot := Layout.plot_bottom.mpr (by rw [parent_corner ℓ.width]; exact hx)
  have he : coords (Lines.origin H δ X - δ) = corner H X := by
    rw [Lines.origin,add_sub_cancel_right,hz.unwrap ht]
  refine ⟨?_,by rw [Plots.home,he,parent_corner ℓ.width]⟩
  intro j
  have h₁ := (step_fits hc).1
  have h₂ := width_min hc
  have h₃ := hc.short
  have h₄ := cube_mem.mp ht j
  simp only [ho] at h₄
  change 16*H ≤ coords (Lines.origin H δ X - δ) j ∧ coords (Lines.origin H δ X - δ) j + 16*H < L
  rw [he]
  omega

omit [Fintype τ] in
theorem local_bound (hc : Climb ℓ g₀ u₀ z₀ L) (ho : ℓ.o = fun _ => 2)
    (hz : ℓ.zoned L) (hx : X ∈ ℓ.blocks) (hr : 17 ≤ R)
    (hg : j₀ ∈ gates (live D J) D.wire)
    (hi : separation (Lines.origin H δ X) (B.path j₀.val).y ≤ 16*H) (f₀ : ↥J → ℝ) :
    |f₀ j₀| ≤ Real.sqrt (fuel (gates (live D J) D.wire) (point B H δ J) f₀ R X) := by
  obtain ⟨h₁,h₂⟩ := inner hc ho hz hx δ
  have he := Plots.home_near (m := 4) ℓ.width h₁ hi (by omega)
  rw [h₂] at he
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (fuel_ge hg (he.mono hr) f₀)

end Mott.Wind.Grid
