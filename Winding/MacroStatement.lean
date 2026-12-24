module

public import Winding.TimedStatement

/-! # Length and lifted winding on the very same cycle -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
namespace Mott.Wind.Spec

variable {L : ℕ}

/-- Keep a cycle only if it contains at least a fraction δ of the particles. -/
def macroSelf (δ : ℝ) (i : Axis) (p : Path L) : ℝ :=
  ∑ A ∈ (cycles p.1).filter (fun A => δ * (L:ℝ)^3 ≤ A.card), pathTurns i p A ^ 2

def macroEvent (L : ℕ) (δ b : ℝ) (i : Axis) : Set (Timed L) :=
  {z | ∃ A ∈ cycles z.1.1, δ * (L:ℝ)^3 ≤ A.card ∧ b * Real.sqrt L ≤ |pathTurns i z.1 A|}

/-- Uniform lower bound for the contribution of macroscopic cycles alone. -/
def MacroMoment : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R δ a : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < δ ∧ 0 < a ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ ∀ i : Axis,
          MeasureTheory.Integrable (fun z : Timed L => macroSelf δ i z.1) μ ∧
          a * L ≤ ∫ z, macroSelf δ i z.1 ∂μ

/-- Uniformly positive probability of a single cycle meeting both thresholds. -/
def MacroWinding : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ ∀ i : Axis,
          MeasurableSet (macroEvent L δ b i) ∧ p ≤ μ.real (macroEvent L δ b i)

end Mott.Wind.Spec
