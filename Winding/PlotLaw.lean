module

public import Winding.PlotCost
public import Winding.BeltLaw

/-! # The marker and all chart tests on the physical canonical mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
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



def atSurvey (ℓ : Layout H) (i : Axis) (r : Fin p) (π : Reel p n m) (c : Toss B.Mark) :=
  ∃ ha : B.Aligned π, surveyBand B α ha ℓ i r c


def surveyProb (ℓ : Layout H) (i : Axis) (r : Fin p) (ξ : ℝ) :=
  (spool B.slots B.z).eval fun π =>
    (fair B.Mark).law.event (fun c => atSurvey B α ℓ i r (B.straight π) c ∧
      2*ξ*p < ((orbit (Mott.turn (B.contacts.replace c (B.straight π))) r).card:ℝ))

theorem align_survey (ξ : ℝ) (h : Climb ℓ g₀ u₀ z₀ L)
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (i : Axis) (r : Fin p) :
    (spool B.slots B.z).eval (fun π => expandTip (markedBox ξ ζ (ℓ.area L (212*u₀)) r)
      (initial B.z) (Mott.turn π)) ≤
      surveyProb B α ℓ i r ξ + Plots.charge ℓ i u₀ z₀ (atFilm B garden α ℓ i hu) := by
  rw [← B.align_law,surveyProb,← Weighted.const_eval _ (spool_total B.slots B.z)
    (Plots.charge ℓ i u₀ z₀ _),← Weighted.eval_add]
  conv_lhs => rw [← Weighted.positive_eval]
  conv_rhs => rw [← Weighted.positive_eval]
  apply Weighted.eval_mono
  intro π hπ
  have ht := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  simp only [B.observable]
  refine (conditional_watch B garden α ht h e hu hz ho i r (fun c =>
    2*ξ*p < ((orbit (Mott.turn (B.contacts.replace c (B.straight π))) r).card:ℝ))).trans
      (add_le_add ?_ le_rfl)
  exact Weighted.event_mono _ fun _ _ he => ⟨⟨ht,he.1⟩,he.2⟩

variable {r₀ h₀ w₀ : ℝ} (cal : Calendar τ m d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
  (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))

def surveyMesh (ℓ : Layout H) (i : Axis) (r : Fin p) (ξ : ℝ) :=
  (P.histories K).eval fun z =>
    if hz : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 then
      surveyProb (registerFilm cal hk hL hp hz) α ℓ i r ξ
    else 0


theorem mesh_survey (ξ : ℝ) (h : Climb ℓ g₀ u₀ z₀ L)
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (i : Axis) (r : Fin p) :
    P.law.eval (markedBox ξ ζ (ℓ.area L (212*u₀)) r) ≤
      surveyMesh α cal hk hL hp P ℓ i r ξ +
        (P.histories K).eval (fun z => Plots.charge ℓ i u₀ z₀ (inspection garden α cal hk hL ℓ i hu z)) := by
  rw [P.law_eval hp,surveyMesh,← Weighted.eval_add]
  apply Weighted.eval_mono
  intro z hz'
  have ht : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  rw [dite_eq_left ht]
  exact align_survey (registerFilm cal hk hL hp ht) garden α ξ h e hu hz ho i r

end Mott.Wind.Plots
