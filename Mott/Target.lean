module

public import Mott.Board

/-! # Target in units U = 1. No choice of the volume is allowed to depend on a new hopping ratio. -/

@[expose] public section
noncomputable section
open Filter
namespace Mott

/-- All thermodynamic conclusions at fixed parameters. -/
def AtParameters (s r : ℝ) : Prop :=
  let β := beta s r
  0 < β ∧
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
    0 < Z L r β ∧
    (∀ x y : Site L, |G r β x y| ≤ C * Real.exp (-c * (separation x y : ℝ))) ∧
    (∀ i : Axis, 0 ≤ stiffness L r β i ∧
      stiffness L r β i ≤ C * Real.exp (-c * L) ∧
      stiffness L r β i = (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3)) ∧
  0 < liminf (fun L : ℕ => P₂ L r β) atTop

/-- The threshold for r may depend on the fixed exchange time s. -/
def Separation3D : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → AtParameters s r

end Mott
