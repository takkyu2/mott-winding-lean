module

public import Winding.RouteThreshold

/-! # Uniformly positive probability on every adequately refined projected mesh -/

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

open Recorder
variable [NeZero L] [NeZero (3*H)]

theorem mesh_probability (T : Timing s r q V Q b d m w) (hL : 3 ≤ L)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g₀ u₀ z₀ L)
    {N' : ℕ} {r' : ℝ} (hx : ClimbExtra ℓ N' M z₀ (2*Catalogue.comparison) ε r')
    (e : Rules ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hm : Margin ℓ M m₁) (hγ : 0 < γ) (hfee : 2*cost ℓ.b / γ ≤ z₀)
    (ht : threshold ℓ M m₁ γ v₁ b₁)
    (hl : LargeBox L m r w γ ζ ℓ (212*u₀)) (hw : 0 ≤ w) (i : Axis) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (Wind.price L) →
      b₁ ≤ meshHit L (L^3) (Grid.fraction H ℓ.b) (v₁*Real.sqrt L) le_rfl n m h T.mesh.pos.le hw i := by
  filter_upwards [hl,eventually_ge_atTop 2048,eventually_ge_atTop m] with n hbox hn hm'
  intro h P hv
  obtain ⟨a,ha⟩ := hbox h P hv
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  obtain ⟨h₁,_,k,hk',hv',hb⟩ := ht
  refine hb _ _ ?_ (mesh garden (readout he) T.blocks.calendar hk hL le_rfl P hc e hs hz
    (T.blocks.ordered he) hm hk' h₁ hv' T.mesh.pos.le hw i a)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Grid.fraction_pos ℓ).le)
  have hi : cost ℓ.b / z₀ ≤ γ/2 := by
    rw [div_le_iff₀ hc.realpos]
    linarith only [(div_le_iff₀ hγ).mp hfee]
  refine le_trans (b := γ-cost ℓ.b/z₀) (by linarith only [hi]) (sub_le_sub ha ?_)
  refine cost_bound hc hx e.fine hz (P.histories_total le_rfl) ?_
  intro t k
  have hd := mul_nonneg hx.fee.le (sq_nonneg (L:ℝ))
  exact rareAt P le_rfl hv hd T hk hL (by omega) hm' garden (Bridge.origin L ℓ t) hz hu
    (hs.plan.run (readout he)) e.start k

end Mott.Wind.Route
