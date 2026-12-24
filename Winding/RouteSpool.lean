module

public import Winding.RouteSeed

/-! # From the aligned settings back to the conditional spool law -/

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
theorem averaged {Ω : Type} (P : Weighted Ω) (ht : P.total = 1) (F G R : Ω → ℝ)
    (h : ∀ w ∈ P.dom, Grid.rate ℓ M m₁ K₁ v₁
      (6*Grid.fraction H ℓ.b*(F w-G w)) (R w)) :
    Grid.rate ℓ M m₁ K₁ v₁ (6*Grid.fraction H ℓ.b*(P.eval F-P.eval G)) (P.eval R) := by
  rw [← Weighted.eval_sub,← Weighted.eval_mul]
  exact Guard.balance.average P ht _ _ h

include h e hu hz ho in
theorem spool_bound (hm : Margin ℓ M m₁) (hp : p = L^3)
    (hk : 0 < K₁) (hv : 0 < v₁) (hv' : v₁ ≤ 1) (i : Axis) (r : Fin p) :
    Grid.rate ℓ M m₁ K₁ v₁
      (6*Grid.fraction H ℓ.b*
        ((spool B.slots B.z).eval (fun π => expandTip (oneBox ζ (ℓ.area L (212*u₀)) r)
          (initial B.z) (Mott.turn π)) - price ℓ u₀ z₀ (tests B garden α ℓ hu)))
      ((spool B.slots B.z).eval (Signal.successAt B i (Grid.fraction H ℓ.b) v₁)) := by
  rw [← B.align_law,← B.align_law (Signal.successAt B i (Grid.fraction H ℓ.b) v₁),
    ← Weighted.const_eval _ (spool_total B.slots B.z) (price ℓ u₀ z₀ _)]
  simp only [← Weighted.positive_eval (spool B.slots B.z)]
  refine averaged _ (by rw [Weighted.positive_total,spool_total]) _ _ _ ?_
  intro π hπ
  have ha := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  simp only [B.observable]
  exact aligned B garden α ha h e hu hz ho hm hp hk hv hv' i r

end Mott.Wind.Route
