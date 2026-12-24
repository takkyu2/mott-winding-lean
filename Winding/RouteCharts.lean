module

public import Winding.RouteBelt

/-! # Producing the static charts for the partially frozen circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Route
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

variable [NeZero K] [NeZero (3*H)] [NeZero p] [DecidableEq τ] [Fintype τ]
variable (B : Book τ L K n m p d) (garden : Garden H L) (α : Stamp N M ≃ τ)
  {π : Reel p n m} (ha : B.Aligned π)

variable {ζ : ℝ} {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}
variable {t : Bridge.Index ℓ.b} {f : ℕ → Bridge.Index ℓ.b}
  {v : Bridge.Index ℓ.b → Point → τ → Chime (3*H)}
  {As : Bridge.Index ℓ.b → Point → Prop} {m₁ : ℕ} {K₁ v₁ : ℝ}

variable (h : Climb ℓ g₀ u₀ z₀ L)
    (e : Rules ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : Ordered B α)
    (hw : checked B garden α ℓ R b k₀ j θ v As)
    (hs : supported ℓ As)

structure Margin (ℓ : Layout H) (M m : ℕ) : Prop where
  base : ℓ.o = fun _ => 2
  lower : 8192 ≤ m
  upper : m < ℓ.n
  enough : Bridge.enough H ℓ.b m
  space : Back.fits ℓ M
  exponent : 0 < ℓ.a

include h e hu hz ho hw in
theorem prepared (hm : Margin ℓ M m₁) (hp : p = L^3)
    (i : Axis) (r : Fin p) (c : Toss B.Mark) :
    let D : Signal B := ⟨π,c,i,r,ha⟩
    Grid.Prepared D α ℓ m₁ (maps B garden α ha ℓ v) As
      (Grid.chosen D α H ℓ.B) g₀ u₀ z₀ := by
  intro D
  refine ⟨h,hm.base,hp,rfl,hm.lower,hm.upper,hm.enough,fun t => ?_⟩
  have hx := at_season B garden _ α ha _ hu hz e.start.rows (hw t)
  exact Back.area ho hz hm.exponent hm.space hx.sound (fun X hX => (hw t X hX).2)

end Mott.Wind.Route
