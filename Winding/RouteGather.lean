module

public import Winding.RouteStart

/-! # Charging the lost mass of the initial box over all chart paths -/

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

theorem gather {ι Ω : Type} [Fintype ι] (P : Weighted Ω) (W : Ω → ℝ) (Q : ι → Ω → Prop)
    (E : Ω → Prop) (C : ℝ) (hl : ∀ x, 0 ≤ W x) (hu' : ∀ x, W x ≤ 1)
    (he : ∀ x, (∀ t, Q t x) → E x)
    (hc : ∀ t, P.eval (fun x => restrictTo (¬Q t x) (W x)) ≤ C) :
    P.eval W ≤ P.event E + (Fintype.card ι:ℝ)*C := by
  rw [Weighted.event_flag]
  have hb := sum_le_sum (s := univ) (fun t _ => hc t)
  rw [sum_const,card_univ,nsmul_eq_mul] at hb
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← Weighted.eval_sum,← Weighted.eval_add]
  refine Weighted.eval_mono _ fun x _ => ?_
  have h₀ (t) (_ : t ∈ (univ : Finset ι)) : 0 ≤ restrictTo (¬Q t x) (W x) := by
    unfold restrictTo
    split <;> first | exact hl _ | exact le_rfl
  by_cases h : ∀ t, Q t x
  · rw [flag_one (he _ h)]
    exact (hu' _).trans (le_add_of_nonneg_right (sum_nonneg h₀))
  obtain ⟨t,ht⟩ := not_forall.mp h
  exact ((show W x = restrictTo (¬Q t x) (W x) from (ite_eq_left ht).symm).trans_le
    (single_le_sum h₀ (mem_univ t))).trans (le_add_of_nonneg_left (flag_nonneg _))

def price (ℓ : Layout H) (u z : ℕ) (As : Bridge.Index ℓ.b → Point → Prop) :=
  (Bridge.charts ℓ.b:ℝ)*toll ℓ u z As + flag (¬supported ℓ As)

include h e hu hz ho hw hs in
theorem all_charts (r : Fin p) (E : Toss B.Mark → Prop)
    (he : ∀ c, (∀ t, follows B garden α ha ℓ v As r t c) → E c) :
    (fair B.Mark).law.eval (weightAt B ℓ u₀ ζ r π) ≤
      (fair B.Mark).law.event E + price ℓ u₀ z₀ As := by
  rw [price,flag_zero (not_not.mpr hs),add_zero,← Bridge.card]
  exact gather _ _ _ _ _ (fun _ => Weighted.event_nonneg _ _)
    (fun _ => (Weighted.event_le _ _).trans_eq (unif_total _)) he
    (one B garden α ha h e hu hz ho hw hs r)

end Mott.Wind.Route
