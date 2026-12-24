module

public import Winding.RouteCharts

/-! # The local seed forces a large winding in the same canonical circuit -/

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
theorem missing (ℓ : Layout H) (As : Bridge.Index ℓ.b → Point → Prop) (u z : ℕ)
    (hn : ¬supported ℓ As) :
    1 ≤ price ℓ u z As := by
  have hl : 0 ≤ lacks ℓ (212*u) (Wind.fine u) (As 0) := Weighted.event_nonneg _ _
  rw [price,flag_one hn]
  unfold toll
  exact le_add_of_nonneg_left (by positivity)

include h e hu hz ho hw in
theorem seed (i : Axis) (r : Fin p) :
    (fair B.Mark).law.eval (weightAt B ℓ u₀ ζ r π) ≤
      (fair B.Mark).law.event (fun c => Grid.good ⟨π,c,i,r,ha⟩ garden α ℓ (maps B garden α ha ℓ v) As)
        + price ℓ u₀ z₀ As := by
  by_cases hs : supported ℓ As
  · exact all_charts B garden α ha h e hu hz ho hw hs r _ (good B garden α ha hw hs i r)
  refine le_add_of_nonneg_of_le (Weighted.event_nonneg _ _)
    (le_trans ?_ (missing ℓ As u₀ z₀ hs))
  exact Weighted.eval_upper _ (fair _).total fun _ _ =>
    (Weighted.event_le _ _).trans_eq (unif_total _)

def tests (ℓ : Layout H) (hu : Sheet ℓ N M R b k₀ j C S θ ε) (t : Bridge.Index ℓ.b) :=
  testedAt ℓ garden (Bridge.origin L ℓ t) B.cal B.two B.large (hu.plan.run α) θ B.bag

theorem law_eq {ι : Type} [DecidableEq ι] [i : Fintype ι] (j : Fintype ι) :
    @Coins.law ι _ j (fair ι) = @Coins.law ι _ i (fair ι) := by
  rw [Subsingleton.elim j i]

set_option maxHeartbeats 700000 in
include h e hu hz ho ha in
theorem aligned (hm : Margin ℓ M m₁) (hp : p = L^3)
    (hk : 0 < K₁) (hv : 0 < v₁) (hv' : v₁ ≤ 1) (i : Axis) (r : Fin p) :
    Grid.rate ℓ M m₁ K₁ v₁
      (6*Grid.fraction H ℓ.b*((fair B.Mark).law.eval (weightAt B ℓ u₀ ζ r π) -
        price ℓ u₀ z₀ (tests B garden α ℓ hu)))
      ((fair B.Mark).law.eval fun c => Signal.successAt B i (Grid.fraction H ℓ.b) v₁
        (B.contacts.replace c π)) := by
  let As := tests B garden α ℓ hu
  have hx (t) := screenAt B garden (Bridge.origin L ℓ t) α hu (A := As t) rfl
  choose v hv₀ using hx
  have hw : checked B garden α ℓ R b k₀ j θ v As := hv₀
  have hs := seed B garden α ha h e hu hz ho hw i r
  have hg := prepared B garden α ha h e hu hz ho hw hm hp i r (fun _ => false)
  have hh := Grid.Prepared.fair hg garden hk hv hv'
  rw [law_eq] at hh
  exact Grid.rate.mono hh hk hv (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hs)
    (mul_nonneg (by norm_num) (Grid.fraction_pos ℓ).le)) le_rfl

end Mott.Wind.Route
