module

public import Winding.BridgeAll

/-! # Uniform pointwise comparison of the exposure with the actual winding power -/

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

def budget (ℓ : Layout H) (M m : ℕ) :=
  (Bridge.charts ℓ.b : ℝ) * cost ℓ M m (radiusCost ℓ M)

omit [NeZero (3*H)] in
theorem budget_nonneg (ℓ : Layout H) (M m : ℕ) : 0 ≤ budget ℓ M m :=
  mul_nonneg (Nat.cast_nonneg _) (cost_nonneg _ _ _ (radiusCost_nonneg _ _))

variable (G : ∀ t, ChartData D (Fs t) α ℓ (Bridge.origin L ℓ t) (As t) (Es t) J g₀ u₀ z₀)
  (ha : ∀ t, calm ℓ (As t)) (he : ∀ t, calm ℓ (Es t))
  (hr : interior D ℓ As Es m₁)
include G ha he hr


theorem bill (hm : 8192 ≤ m₁) (hn : m₁ < ℓ.n) :
    Detect.billAt (live D J) (seamLoad D) D.focus D.wire ≤
      budget ℓ M m₁ * Detect.powerAt (live D J) (seamLoad D) D.focus D.wire := by
  classical
  have h₀ := G 0
  let w := fun t => centre D J (Bridge.origin L ℓ t) ℓ
  have hh (j) (hj : j ∈ gates (live D J) D.wire) : ∃ t ∈ univ, j ∈ w t := by
    obtain ⟨t,ht⟩ := Bridge.cover h₀.climb h₀.base (hm.trans hn.le) (B.path j.val).y
    exact ⟨t,mem_univ _,mem_filter.mpr ⟨hj,ht⟩⟩
  have he := Shell.whole _ (seamLoad D) univ w hh
    (fun t _ => (G t).pay (ha _) (he _) hm hn (hr.2 _) (radiusCost_nonneg _ _)
      (connect_all G ha he hr _))
  rw [card_univ,Bridge.card] at he
  exact he

end Mott.Wind.Grid
