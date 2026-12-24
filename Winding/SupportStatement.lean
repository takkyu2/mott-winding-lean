module

public import Winding.TimeStatement

/-! # Positive support of all cycle windings, and strictly positive finite-volume curvature -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory
namespace Mott.Wind.Spec

def Prescribed {L : ℕ} (x : Named L) (σ : Wiring (L^3))
    (k : Finset (Particle L) → Axis → ℤ) (z : Sample L) : Prop :=
  z.2.2.1 = x ∧ z.2.1 = σ ∧ ∀ A ∈ cycles σ, ∀ i : Axis,
    turn z.2.2.2 i A = k A i ∧ lift z.2.2.2 i A = L * k A i

/-- For every initial labelled configuration and permutation, all integer
three-vectors on the distinct cycles occur at positive hopping. -/
def FullSupport : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
    let r := t/U
    let B := β*U
    let μ := gibbs L r B
    (∀ x : Named L, ∀ σ : Wiring (L^3), ∀ k : Finset (Particle L) → Axis → ℤ,
      0 < μ.real {z | Prescribed x σ k z} ∧
        ∃ v, 0 < pathMass U t β (σ,x,v) ∧ ∀ A ∈ cycles σ, ∀ i : Axis,
          pathLift i (σ,x,v) A = L * k A i) ∧
    (∀ i : Axis, 0 < I L r B i ∧ 0 < I L r B i + J L r B i ∧ 0 < helicity L U r β i) ∧
    (2 ≤ L → ∀ x : Named L,
      0 < μ.real {z | z.2.2.1 = x ∧ z.2.1 = 1 ∧ ∀ i : Axis, opposed i z} ∧
      0 < μ.real {z | z.2.2.1 = x ∧ z.2.1 = 1 ∧ neutral z ∧ ∀ i : Axis, withinCycle i z = 0})

end Mott.Wind.Spec
