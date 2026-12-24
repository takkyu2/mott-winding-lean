module

public import Winding.BridgeAvoid

/-! # Many choices of the root in the same real cycle, avoiding all large failures -/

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

open scoped Classical

def seats (D : Signal B) (ℓ : Layout H) (δ : Site L) (A E : Point → Prop) :=
  univ.filter (fun s => B.Regular s ∧ rootPort n m (B.name s) ∈ D.wire ∧
    Shell.clean ℓ A E (Plots.home H δ s))

omit [NeZero (3*H)] in
theorem ChartData.seats_count (G : ChartData D F α ℓ δ A E J g₀ u₀ z₀)
    (ha : calm ℓ A) (he : calm ℓ E) :
    stride ℓ^3 ≤ 2*(seats D ℓ δ A E).card := by
  have hh : Bridge.good ℓ A E ⊆ (seats D ℓ δ A E).image (Plots.home H δ) := by
    intro X hx
    obtain ⟨y,hy,ht,hw⟩ := G.occupied_site (Bridge.good_iff.mp hx)
    have hn : Plots.home H δ (wrap L y+δ) = X := by
      have hp : y ∈ ℓ.plot := Layout.plot_bottom.mpr (by
        rw [(mem_tiles ℓ.width).mp hy]; exact (mem_filter.mp hx).1)
      rw [Plots.home,add_sub_cancel_right,G.zone.unwrap hp]
      exact (mem_tiles ℓ.width).mp hy
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,ht,hw,hn.symm ▸ Bridge.good_iff.mp hx⟩,hn⟩
  exact (Bridge.volume G.climb G.base ha he).trans
    (Nat.mul_le_mul_left _ ((card_le_card hh).trans card_image_le))

def survivors (D : Signal B) (ℓ : Layout H) (m : ℕ)
    (As Es : Bridge.Index ℓ.b → Point → Prop) :=
  seats D ℓ (Bridge.origin L ℓ 0) (As 0) (Es 0) \ Bridge.banned ℓ L m As Es

def roots (D : Signal B) (ℓ : Layout H) (m : ℕ)
    (As Es : Bridge.Index ℓ.b → Point → Prop) :=
  (survivors D ℓ m As Es).image B.name

omit [NeZero (3*H)] in
theorem root_count
    (G : ChartData D (Fs 0) α ℓ (Bridge.origin L ℓ 0) (As 0) (Es 0) J g₀ u₀ z₀)
    (ha : ∀ t, Plots.Tame ℓ (As t)) (he : ∀ t, Plots.Tame ℓ (Es t))
    (hm : 8192 ≤ m₁) (h₀ : Bridge.enough H ℓ.b m₁) :
    L^3 ≤ 4*Bridge.factor H ℓ.b*(roots D ℓ m₁ As Es).card := by
  rw [roots,card_image_of_injOn]
  · exact Bridge.survivors G.climb ha he hm h₀
      (G.seats_count (solo_calm (ha 0).1) (solo_calm (he 0).1))
  exact fun _ hx _ hy => B.name_inj (mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.1
    (mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.1

end Mott.Wind.Grid
