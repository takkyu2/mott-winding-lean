module

public import Winding.GridBuffer

/-! # Bounded motion in the window and the gauge law on all incoming edges -/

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

omit [Fintype τ] in
theorem motion (D : Signal B) (J : Finset B.Mark) (v : Port p n m)
    (hc : Climb ℓ g₀ u₀ z₀ L) (ho : ℓ.o = fun _ => 2)
    (hp : Shell.RoomAt ℓ A E X k₁)
    (hs : Near (ℓ.b^(460*k₁)) X (Back.loc B H δ ((live D J).run (setting D J) v))) :
    Near 1 (Back.loc B H δ ((live D J).run (setting D J) v)) (Back.loc B H δ v) ∧
      cushioned 1 δ (B.chart.site v) := by
  rw [Back.loc,physical] at hs ⊢
  have hi := buffer (s := B.chart.dest v) hc ho hp hs
  have hd : separation (B.chart.dest v) (B.chart.site v) ≤ 1 := by
    rw [sep_symm]
    simpa only [sep_self,zero_add] using (cubic_sep (B.chart.site v) (B.follows_edge v)).2
  exact ⟨close_box ℓ.width (separated_local (hi.mono (by decide : 1 ≤ 2)) hd) ℓ.width,
    hi.move hd⟩

omit [Fintype τ] in
theorem edges (D : Signal B) (J : Finset B.Mark) (δ : Site L)
    (hc : Climb ℓ g₀ u₀ z₀ L) (ho : ℓ.o = fun _ => 2)
    (hp : Shell.RoomAt ℓ A E X k₁) :
    Shell.closeEdges (live D J) (setting D J) D.wire (Back.loc B H δ) X (ℓ.b^(460*k₁)) :=
  fun v _ hs => (motion D J v hc ho hp hs).1

omit [Fintype τ] in
theorem exact_step (D : Signal B) (J : Finset B.Mark) (v : Port p n m)
    (hc : Climb ℓ g₀ u₀ z₀ L) (ho : ℓ.o = fun _ => 2)
    (hp : Shell.RoomAt ℓ A E X k₁)
    (hf : ¬Near (ℓ.b^(460*k₁)+1) X (Back.loc B H δ D.focus))
    (hs : Near (ℓ.b^(460*k₁)) X (Back.loc B H δ ((live D J).run (setting D J) v))) :
    gaugeAt D δ v - gaugeAt D δ ((live D J).run (setting D J) v) =
      centered D.wire D.focus (seamLoad D) v := by
  obtain ⟨hh,hi⟩ := motion D J v hc ho hp hs
  have hn : D.focus ≠ v := by rintro rfl; exact hf (hs.trans hh)
  rw [gaugeAt,gaugeAt,physical,centered,ite_eq_right hn,sub_zero,
    seamLoad,filmD_site,seam_at B.large hi (B.follows_edge v)]
  ring

end Mott.Wind.Grid
