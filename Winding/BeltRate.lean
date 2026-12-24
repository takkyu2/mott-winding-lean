module

public import Winding.BeltFee
public import Winding.BeltLaw

/-! # Positive band probability for the label selected before any switch is exposed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s₁ t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

open Filter
variable [NeZero K] [NeZero (3*H)] [NeZero p]
  {Q V : ℕ} {s q D r h w γ ζ : ℝ}
  {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}


def MarkedBox (L m : ℕ) (r w γ ζ ξ : ℝ) [NeZero L] (ℓ : Layout H) (l : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∀ v : ℝ,
    ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) v (w / ((n+1:ℕ):ℝ)),
    P.Projected (L^3) (price L) →
    ∃ a : Fin (L^3), γ ≤ P.law.eval (markedBox ξ ζ (ℓ.area L l) a)

theorem belt_rate (ξ : ℝ) (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hp : p ≤ K) (hv : P.Projected K (D*(L:ℝ)^2))
    (T : Timing s r q V Q b d m w) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (hn : 2048 ≤ n+1) (hm : m ≤ n)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g₀ u₀ z₀ L) {N' : ℕ} {r' : ℝ} (hx : ClimbExtra ℓ N' M z₀ D ε r')
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (a : Fin p) (i : Axis) :
    P.law.eval (markedBox ξ ζ (ℓ.area L (212*u₀)) a) ≤
      meshBelt garden (readout he) T.blocks.calendar hk hL hp P ℓ i a ξ +
        chartCost ℓ.b / z₀ := by
  refine (mesh_band garden (readout he) T.blocks.calendar hk hL hp P ξ hc e hs hz
    (T.blocks.ordered he) i a).trans (add_le_add le_rfl ?_)
  have hd := mul_nonneg hx.fee.le (sq_nonneg (L:ℝ))
  refine chart_fee_bound hc hx e.fine hz (P.histories_total hp) ?_ i
  intro a' k
  exact rareAt P hp hv hd T hk hL hn hm garden (sh L ℓ i a') hz hu
    (hs.plan.run (readout he)) e.start k

omit [NeZero K] [NeZero p] in
theorem belt_positive {ξ : ℝ} (T : Timing s r q V Q b d m w) (hL : 3 ≤ L)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g₀ u₀ z₀ L)
    {N' : ℕ} {r' : ℝ} (hx : ClimbExtra ℓ N' M z₀ (2*Catalogue.comparison) ε r')
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hl : MarkedBox L m r w γ ζ ξ ℓ (212*u₀))
    (hγ : 0 < γ) (hfee : 2*chartCost ℓ.b / γ ≤ z₀) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) →
      ∃ a : Fin (L^3), ∃ hk : 2 ≤ L^3, ∀ i,
        γ/2 ≤ meshBelt garden (readout he) T.blocks.calendar hk hL le_rfl P ℓ i a ξ := by
  filter_upwards [hl,eventually_ge_atTop 2048,eventually_ge_atTop m] with n hbox hn hm
  intro h P hv
  obtain ⟨a,ha⟩ := hbox h P hv
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  refine ⟨a,hk,fun i => ?_⟩
  have hh := ha.trans (belt_rate (D := 2*Catalogue.comparison) ξ P le_rfl hv T hk hL
    (by omega) hm garden hz hu he hs hc hx e a i)
  have ht : chartCost ℓ.b / z₀ ≤ γ/2 := by
    rw [div_le_iff₀ hc.realpos]
    linarith only [(div_le_iff₀ hγ).mp hfee]
  linarith only [hh,ht]

end Mott.Wind
