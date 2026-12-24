module

public import Winding.RouteChain

/-! # The same time-zero realization at the start of each walk -/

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

include e hu hz ho hw in
theorem start (hf : Bridge.Walk L ℓ t f) :
    ((maps B garden α ha ℓ v ∘ f) 0).Realization ℓ ((As ∘ f) 0) (B.chart.profile (0,0))
      (fun c => Mott.turn (B.contacts.replace c π)) C S (rates 0) := by
  have hw' := hw 0
  rw [Bridge.start_zero] at hw'
  have h' := initial_realization B garden α ha (v 0) hu hz e.start ho hw'
  simp only [Function.comp_apply,hf.start,maps,Bridge.start_zero]
  exact { h' with
    season := widen_season h'.season e.fine.pos (e.order 0 (Nat.zero_le _))
    costs := e.costs 0 (Nat.zero_le _) }

def follows (ℓ : Layout H) (v : Bridge.Index ℓ.b → Point → τ → Chime (3*H))
    (As : Bridge.Index ℓ.b → Point → Prop) (r : Fin p) (t : Bridge.Index ℓ.b) (c : Toss B.Mark) :=
  Star.secured (maps B garden α ha ℓ v t) ℓ (As t) (rootPort N M r) c

def weightAt (ℓ : Layout H) (u : ℕ) (ζ : ℝ) (r : Fin p) (π : Reel p n m) (c : Toss B.Mark) :=
  oneBox ζ (ℓ.area L (212*u)) r (B.chart.profile (0,0),Mott.turn (B.contacts.replace c π))

def toll (ℓ : Layout H) (u z : ℕ) (As : Bridge.Index ℓ.b → Point → Prop) :=
  2*lacks ℓ (212*u) (Wind.fine u) (As 0) + ((Bridge.depth ℓ.b:ℝ)+2)/z

def restrictTo (P : Prop) (x : ℝ) := if P then x else 0

include h e hu hz ho hw hs in
theorem one (r : Fin p) (t : Bridge.Index ℓ.b) :
    (fair B.Mark).law.eval (fun c => restrictTo (¬follows B garden α ha ℓ v As r t c)
      (weightAt B ℓ u₀ ζ r π c)) ≤ toll ℓ u₀ z₀ As := by
  obtain ⟨f,hf⟩ := Bridge.walk L ℓ t
  have hc := chain B garden α ha h e hu hz hw hs hf
  have hi := Star.density_seed h hc (start B garden α ha e hu hz ho hw hf)
    e.amount r (fun c => ¬follows B garden α ha ℓ v As r t c)
  rw [event_none (fun c he => he.2 (by
    have hh := he.1 (Bridge.length t) le_rfl
    simp only [Function.comp_apply,hf.finish] at hh
    exact hh)),zero_add,Function.comp_apply,hf.start] at hi
  exact hi.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr (Bridge.length_bound t)) le_rfl) (Nat.cast_nonneg _)))

end Mott.Wind.Route
