module

public import Winding.RouteProbability
public import Winding.DetectTime

/-! # A lower bound on the exact timed paths with the selected scales -/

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

open Recorder Spec
variable [NeZero L] [NeZero (3*H)] {U t β : ℝ}

theorem physical (T : Timing s (t/U) q V Q b d m w) (hL : 3 ≤ L)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g₀ u₀ z₀ L)
    {N' : ℕ} {r' : ℝ} (hx : ClimbExtra ℓ N' M z₀ (2*Catalogue.comparison) ε r')
    (e : Rules ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hm : Margin ℓ M m₁) (hγ : 0 < γ) (hfee : 2*cost ℓ.b / γ ≤ z₀)
    (ht : threshold ℓ M m₁ γ v₁ b₁)
    (hl : LargeBox L m (t/U) w γ ζ ℓ (212*u₀))
    (hU : 0 < U) (ht' : 0 < t) (hβ : 0 < β) (hen : beta s (t/U) = β*U) (i : Axis) :
    Grid.fraction H ℓ.b * b₁ / 8 ≤
      (timedGibbs L U t β).real (macroEvent L (Grid.fraction H ℓ.b)
        (reduction (Grid.fraction H ℓ.b) v₁ b₁) i) := by
  have hw : 0 ≤ w := by linarith only [T.mesh.lower]
  refine probability_transfer_often hL hU ht'.le hβ le_rfl m 0 hw (T.mesh.length.symm.trans hen)
    i ht.1 (Grid.fraction_pos ℓ) ht.2.1 (Eventually.frequently ?_)
  filter_upwards [mesh_probability T hL garden hz hu he hs hc hx e hm hγ hfee ht hl hw i]
    with n hn
  obtain ⟨k,P,hp⟩ := project_uniform T.mesh hL n
  rw [hit_shift le_rfl n m 0 k]
  exact hn k P hp

end Mott.Wind.Route
