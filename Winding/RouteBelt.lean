module

public import Winding.RouteGather

/-! # A walk along one axis gives the belt, retaining the original root -/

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

omit [NeZero (3*H)] in
theorem axis_index (L : ℕ) [NeZero L] (ℓ : Layout H) (i : Axis)
    (a : ℕ) (ha : a ≤ chartCount ℓ.b) :
    ∃ t, Bridge.origin L ℓ t = sh L ℓ i a := by
  refine ⟨fun j => if j = i then ⟨a,Nat.lt_succ_of_le ha⟩ else 0,?_⟩
  rw [Bridge.origin,sh,offset]
  apply congrArg (wrap L)
  funext j
  split <;> simp

include hw hs in
omit [Fintype τ] in
theorem band (i : Axis) (r : Fin p) (c : Toss B.Mark)
    (he : ∀ t, follows B garden α ha ℓ v As r t c) :
    belt B garden α ha ℓ i r c := by
  intro a ha'
  obtain ⟨t,ht⟩ := axis_index L ℓ i a ha'
  rw [← ht]
  have h₁ := (hs.1 t i).1
  let F := maps B garden α ha ℓ v t
  have h₂ : secure F ℓ (As t) (rootPort N M r) c :=
    fun h' => (he t).1 (unsafe_mono (fun _ h => h.1) h')
  refine ⟨v t,rootMask F ℓ (As t) (rootPort N M r) c,calm_of_two h₁ h₂,?_,?_⟩
  · exact fun _ hx => (h₂.fit h₁ hx).2 0
  exact fun X hx => (hw t X (h₂.fit h₁ hx).1).2

include hw hs in
theorem good (i : Axis) (r : Fin p) (c : Toss B.Mark)
    (he : ∀ t, follows B garden α ha ℓ v As r t c) :
    let D : Signal B := ⟨π,c,i,r,ha⟩
    Grid.good D garden α ℓ (maps B garden α ha ℓ v) As := by
  intro D
  refine ⟨band B garden α ha hw hs i r c he,hs.2,fun t => ?_⟩
  exact Plots.Tame.mono (he t) fun _ ht => Lines.certify ht

end Mott.Wind.Route
