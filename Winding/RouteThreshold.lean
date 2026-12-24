module

public import Winding.RouteMesh
public import Winding.Uniform

/-! # Fixing both winding and probability thresholds before the volume and the ratio -/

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

def threshold (ℓ : Layout H) (M m₁ : ℕ) (γ v₁ b₁ : ℝ) :=
  0 < v₁ ∧ 0 < b₁ ∧ ∃ K₁ : ℝ, 0 < K₁ ∧ v₁ ≤ 1 ∧
    ∀ G R : ℝ, 6*Grid.fraction H ℓ.b*(γ/2) ≤ G →
      Grid.rate ℓ M m₁ K₁ v₁ G R → b₁ ≤ R

theorem choose (ℓ : Layout H) (M m₁ : ℕ) (hγ : 0 < γ) :
    ∃ v₁ b₁ : ℝ, threshold ℓ M m₁ γ v₁ b₁ := by
  have hf := Grid.fraction_pos ℓ
  obtain ⟨K₁,v₁,b₁,hK,hv,hx,hb,hh⟩ := Guard.thresholds hf (Grid.factor_pos ℓ)
    (Grid.motion_nonneg ℓ m₁) (Grid.budget_nonneg ℓ M m₁)
    (by positivity : 0 < 6*Grid.fraction H ℓ.b*(γ/2))
  exact ⟨v₁,b₁,hv,hb,K₁,hK,hx,hh⟩

theorem threshold.resize {n d : ℕ} (ht : threshold ℓ M m₁ γ v₁ b₁) (h : n ≤ d) :
    threshold (ℓ.resize h) M m₁ γ v₁ b₁ := ht

end Mott.Wind.Route
