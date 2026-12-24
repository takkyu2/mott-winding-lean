module

public import Winding.GridDamp

/-! # Extending the clean bound to every assigned gate -/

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

def priceR (ℓ : Layout H) (C : ℝ) := 2 * (C + 54 * limit H ℓ.B)

theorem priceR_nonneg (ℓ : Layout H) (hC : 0 ≤ C₀) : 0 ≤ priceR ℓ C₀ := by
  unfold priceR; positivity

def linked (D : Signal B) (J : Finset B.Mark) (δ : Site L)
    (ℓ : Layout H) (A E : Point → Prop) (C : ℝ) :=
  ∀ v ∈ D.wire, Shell.clean ℓ A E (Back.loc B H δ v) →
    Probe.resistance (live D J) D.wire D.focus D.focus v ≤ C


namespace ChartData
variable (G : ChartData D F α ℓ δ A E J g₀ u₀ z₀) [NeZero (3*H)]
include G

omit [NeZero (3*H)] in
theorem bound (hp : Shell.RoomAt ℓ A E X k₁)
    (hC : 0 ≤ C₀) (hr : linked D J δ ℓ A E C₀) (hv : v ∈ D.wire)
    (hs : Near 1 X (Back.loc B H δ v)) :
    Probe.resistance (live D J) D.wire D.focus D.focus v ≤
      (C₀ + 54 * limit H ℓ.B) * (ℓ.b:ℝ)^(18*k₁) :=
  Shell.via_short _ (built D J) (realizes D J) hp (edges D J δ G.climb G.base hp)
    (shared D J δ H) (capacity G.pocket.subset ℓ.width δ) hC (fun x hx _ => hr x hx) hv hs

omit [NeZero (3*H)] in
theorem cap (hp : Shell.RoomAt ℓ A E (point B H δ J j₀) k₁)
    (hC : 0 ≤ C₀) (hr : linked D J δ ℓ A E C₀) (hj : j₀ ∈ gates (live D J) D.wire) :
    Shell.resistanceCap (live D J) D.focus D.wire j₀ ℓ.b k₁ (priceR ℓ C₀) := by
  obtain ⟨hl,hr'⟩ := (mem_gates _).mp hj
  have h₁ : Back.loc B H δ ((live D J).run (setting D J) ((live D J).left j₀)) =
      point B H δ J j₀ := congrFun (address D H δ J) j₀
  have h₂ := (shared D J δ H j₀).symm.trans h₁
  have he := edges D J δ G.climb G.base hp
  have hg (v) (hv : v ∈ D.wire)
      (hh : Back.loc B H δ ((live D J).run (setting D J) v) = point B H δ J j₀) :=
    G.bound hp hC hr hv (show Near 1 (point B H δ J j₀) (Back.loc B H δ v) by
      have := he v hv (by rw [hh]; exact Near.refl _ _)
      rwa [hh] at this)
  unfold Shell.resistanceCap priceR
  exact (add_le_add (hg _ hl h₁) (hg _ hr' h₂)).trans_eq (by ring)

end ChartData

end Mott.Wind.Grid
