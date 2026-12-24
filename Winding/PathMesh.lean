module

public import Winding.PathCost
public import Winding.PlotPositive
public import Winding.CertTime

/-! # From the chart density to simultaneous length and winding on a single cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s₁ t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

variable [NeZero K] [NeZero (3*H)] [NeZero p]
  {Q V : ℕ} {s q D r h w γ ζ : ℝ}
  {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}




variable {r₀ h₀ w₀ : ℝ} {ξ : ℝ}

omit [NeZero (3*H)] in
theorem survey_fraction [DecidableEq τ] [Fintype τ] (α : Stamp N M ≃ τ)
    (cal : Calendar τ m d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
    (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (hc : Climb ℓ g₀ u₀ z₀ L) (ho : ℓ.o = fun _ => 2) (i : Axis) (a : Fin p) (ξ : ℝ) :
    surveyMesh α cal hk hL hp P ℓ i a ξ ≤ meshFraction α cal hk hL hp P ℓ i a (budget ℓ.b) ξ := by
  refine (P.histories K).eval_mono fun z hz => ?_
  split
  · refine Weighted.eval_mono _ fun π _ => Weighted.event_mono _ ?_
    rintro c _ ⟨⟨ha,hW⟩,hs⟩
    exact ⟨⟨ha,Watched.full hc ho hW⟩,hs⟩
  exact le_rfl

open Recorder
omit [NeZero K] [NeZero p] in
theorem macro_from_box {ξ : ℝ} (T : Timing s r q V Q b d m w) (hL : 3 ≤ L)
    (garden : Garden H L) (hz : ℓ.zoned L) (ho : ℓ.o = fun _ => 2)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g₀ u₀ z₀ L)
    {N' : ℕ} {r' : ℝ} (hx : ClimbExtra ℓ N' M z₀ (2*Catalogue.comparison) ε r')
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hl : MarkedBox L m r w γ ζ ξ ℓ (212*u₀)) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hfee : 2*surveyCost ℓ.b / γ ≤ z₀) (i : Axis) :
    macroGain ℓ ξ γ (budget ℓ.b) * L ≤ exactMean squares (sizeCut (L^3) (ξ/3)) L r (beta s r) i := by
  refine macro_from_mesh hξ (budget_nonneg _) hγ T.mesh hL i hc T.blocks.calendar (readout he) ?_
  filter_upwards [density_positive T hL garden hz hu he hs hc hx e hl hγ hfee] with n hn
  intro h P hp
  obtain ⟨a,hk,ha⟩ := hn h P hp
  exact ⟨a,hk,fun j => (ha j).trans
    (survey_fraction (readout he) T.blocks.calendar hk hL le_rfl P hc ho j a ξ)⟩

end Mott.Wind.Plots
