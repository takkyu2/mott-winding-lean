module

public import Winding.MacroPairStatement

/-! # Uniform coexistence, cancellation before averaging the first cycle, and the same-cycle event -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Spec
set_option synthInstance.maxSize 512

open MeasureTheory
variable {L : ℕ}

/-- Absolute value after summation over all *other* cycles but before summation
over the distinguished first cycle. -/
def pathResidual (i : Axis) (x : Path L) : ℝ :=
  ∑ A ∈ cycles x.1, |pathTurns i x A ^ 2 +
    ∑ B ∈ (cycles x.1).erase A, pathTurns i x A * pathTurns i x B|

def hasCompensation (i : Axis) (x : Path L) (A : Finset (Particle L)) :=
  (∑ B ∈ (cycles x.1).erase A, pathTurns i x B) = -pathTurns i x A ∧
  ∃ B ∈ (cycles x.1).erase A, pathTurns i x A * pathTurns i x B < 0

/-- The same event witnesses a large cycle, a large winding on that cycle
and exact cancellation against the other cycles. Its probability stays positive.
Only the first index of the ordered cross term is restricted in size. -/
def MacroCancellation : Prop :=
  ∃ s₀ : ℝ, 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p a : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 0 < a ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧ ∀ i : Axis,
          let E := macroOpposed L δ b i
          let Q := ∫ z in E, macroSelf δ i z.1 ∂μ
          let X := ∫ z, macroSelf δ i z.1 ∂μ
          let Y := ∫ z, macroCross δ i z.1 ∂μ
          MeasurableSet E ∧ p ≤ μ.real E ∧
          (∀ z ∈ E, pathNeutral z.1 ∧ ∃ A ∈ cycles z.1.1, δ * (L:ℝ)^3 ≤ A.card ∧
            b * Real.sqrt L ≤ |pathTurns i z.1 A| ∧ hasCompensation i z.1 A) ∧
          MeasureTheory.Integrable (fun z => macroSelf δ i z.1) μ ∧
          MeasureTheory.Integrable (fun z => macroCross δ i z.1) μ ∧
          MeasureTheory.Integrable (fun z => pathResidual i z.1) μ ∧
          a * L ≤ Q ∧ Q ≤ X ∧ (∫ z in E, macroCross δ i z.1 ∂μ) = -Q ∧
          (∫ z, pathResidual i z.1 ∂μ) ≤ Real.exp (-(L:ℝ)/2) ∧
          |X+Y| ≤ Real.exp (-(L:ℝ)/2) ∧ Y/L ≤ -(a/2) ∧
          |Y/X+1| ≤ Real.exp (-(L:ℝ)/2)/(a*L)

end Mott.Wind.Spec
