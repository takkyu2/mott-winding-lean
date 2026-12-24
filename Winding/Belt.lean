module

public import Winding.Itinerary

/-! # Simultaneous control of a marked cycle on an entire periodic band -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

variable [NeZero K] [NeZero (3*H)] [NeZero p] [DecidableEq τ] [Fintype τ]
variable (B : Book τ L K n m p d) (garden : Garden H L) (off : Site L) (α : Stamp N M ≃ τ)
  {π : Reel p n m} (ha : B.Aligned π) (w : Point → τ → Chime (3*H))

variable {ζ : ℝ} {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}
  {v : ℕ → Point → τ → Chime (3*H)} {A₀ : ℕ → Point → Prop}


structure Patch (ℓ : Layout H) (r : Fin p) (c : Toss B.Mark) (A : Point → Prop) : Prop where
  clear : calm ℓ A
  fit : ∀ X, intact ℓ A X → (localAtlas B garden off α ha w).FitRow
    ℓ.B ℓ.K ℓ.a {rootPort N M r} c 0 X
  shows : ∀ X, intact ℓ A X → B.Shows (sceneAt garden off X) (w X)

def belt (ℓ : Layout H) (i : Axis) (r : Fin p) (c : Toss B.Mark) :=
  ∀ a ≤ chartCount ℓ.b, ∃ w A, Patch B garden (sh L ℓ i a) α ha w ℓ r c A

def allStocked (ℓ : Layout H) (i : Axis) (A₀ : ℕ → Point → Prop) :=
  ∀ a ≤ chartCount ℓ.b, stocked ℓ i (A₀ a)

omit [Fintype τ] in
theorem belt_from_chain
    (hw : verified B garden α ℓ i R b k₀ j θ v A₀)
    (hs : allStocked ℓ i A₀) (r : Fin p) {c : Toss B.Mark}
    (hc : working (tour B garden α ha ℓ i v) ℓ A₀ (rootPort N M r) (chartCount ℓ.b) c) :
    belt B garden α ha ℓ i r c := by
  intro a ha'
  have ht := hc a ha'
  have hh := (hs a ha').1
  let F := tour B garden α ha ℓ i v a
  refine ⟨v a,rootMask F ℓ (A₀ a) (rootPort N M r) c,calm_of_two hh ht,?_,?_⟩
  · exact fun _ hx => (ht.fit hh hx).2 0
  · exact fun X hx => (hw a X (ht.fit hh hx).1).2

def atFilm (ℓ : Layout H) (i : Axis) (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (a : ℕ) :=
  testedAt ℓ garden (sh L ℓ i a) B.cal B.two B.large (hu.plan.run α) θ B.bag

def fee (ℓ : Layout H) (i : Axis) (u z : ℕ) (A₀ : ℕ → Point → Prop) :=
  2*lacks ℓ (212*u) (fine u) (A₀ 0) + ((chartCount ℓ.b:ℝ)+2)/z +
    flag (¬allStocked ℓ i A₀)

theorem conditional_belt (h : Climb ℓ g₀ u₀ z₀ L)
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (i : Axis) (r : Fin p) (T : Toss B.Mark → Prop) :
    (fair B.Mark).law.eval (fun c => if T c then oneBox ζ (ℓ.area L (212*u₀)) r
      (B.chart.profile (0,0),Mott.turn (B.contacts.replace c π)) else 0) ≤
        (fair B.Mark).law.event (fun c => belt B garden α ha ℓ i r c ∧ T c) +
        fee ℓ i u₀ z₀ (atFilm B garden α ℓ i hu) := by
  let E := atFilm B garden α ℓ i hu
  by_cases hs : allStocked ℓ i E
  · have hx (a : ℕ) := screenAt B garden (sh L ℓ i a) α hu (A := E a) rfl
    choose v hv using hx
    have hw : verified B garden α ℓ i R b k₀ j θ v E := hv
    have hd := make_chain B garden α ha h e hu hz hw hs
    have hc := hd.seed h (start_chain B garden α ha e hu hz ho hw) e.amount r T
    have hh := (fair B.Mark).law.event_mono (fun c _ =>
      And.imp_left (c := T c) (belt_from_chain B garden α ha hw hs r (c := c)))
    rw [fee,flag_zero (not_not.mpr hs),add_zero,← add_assoc]
    exact hc.trans (add_le_add (add_le_add hh le_rfl) le_rfl)
  rw [fee,flag_one hs]
  have ht : 0 ≤ lacks ℓ (212*u₀) (fine u₀) (E 0) := Weighted.event_nonneg _ _
  have hi : 0 ≤ ((chartCount ℓ.b:ℝ)+2)/z₀ := by positivity
  refine le_add_of_nonneg_of_le (Weighted.event_nonneg _ _) ?_
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (mul_nonneg zero_le_two ht) hi))
  refine Weighted.eval_upper _ (fair _).total fun c _ => ?_
  split
  · exact (Weighted.event_le _ _).trans_eq (unif_total _)
  exact zero_le_one

end Mott.Wind
