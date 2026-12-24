module

public import Winding.RouteCost
public import Winding.DetectSpool

/-! # All chart fees and the large winding refer to one projected film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Route
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
  {ℓ : Layout H} {Q V : ℕ} {s q D r h w γ ζ : ℝ}
  {u₀ g₀ z₀ m₀ t₀ m₁ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}
  {K₁ v₁ b₁ : ℝ}
variable [NeZero L] [NeZero K] [NeZero (3*H)] {τ : Type} [DecidableEq τ] [Fintype τ]
  (garden : Garden H L) (α : Stamp N M ≃ τ) (cal : Calendar τ m d)
  (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : L^3 ≤ K)
  (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))

def inspection (ℓ : Layout H) (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (z : Film (Site L) K n m) (t : Bridge.Index ℓ.b) :=
  testedAt ℓ garden (Bridge.origin L ℓ t) cal hk hL (hu.plan.run α) θ (pieces (cubicGraph L) z)

theorem mesh (hc : Climb ℓ g₀ u₀ z₀ L)
    (e : Rules ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hm : Margin ℓ M m₁) (hK : 0 < K₁) (hv : 0 < v₁) (hv' : v₁ ≤ 1)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) (a : Fin (L^3)) :
    Grid.rate ℓ M m₁ K₁ v₁
      (6*Grid.fraction H ℓ.b*
        (P.law.eval (oneBox ζ (ℓ.area L (212*u₀)) a) -
          (P.histories K).eval (fun z => price ℓ u₀ z₀ (inspection garden α cal hk hL ℓ hu z))))
      (Recorder.meshHit L K (Grid.fraction H ℓ.b) (v₁*Real.sqrt L) hp n m h hr hw i) := by
  rw [P.law_eval hp,Recorder.meshHit,actual,Weighted.joint_eval]
  refine averaged _ (P.histories_total hp) _ _ _ ?_
  intro z hz'
  have he : canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  rw [Weighted.positive_eval]
  exact spool_bound (registerFilm cal hk hL hp he) garden α hc e hu hz ho hm rfl hK hv hv' i a

end Mott.Wind.Route
