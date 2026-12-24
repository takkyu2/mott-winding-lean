module

public import Winding.MacroStrongStatement
public import Winding.TagStatement

/-! # A common set of scales for the physical response, same-cycle winding and cancellation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Spec
set_option synthInstance.maxSize 512

open MeasureTheory

/-- The two sums, the selected cycle, each prescribed set of labels and
the curvature all use a single Gibbs measure and the same cutoffs. -/
def JointAxis (L : ℕ) (U t β C δ b p : ℝ) (i : Axis) : Prop :=
  let μ := timedGibbs L U t β
  let I := timedI L U t β i
  let J := timedJ L U t β i
  let F := magneticFree L U t β i
  let E := macroOpposed L δ b i
  let Q := ∫ z in E, macroSelf δ i z.1 ∂μ
  let X := ∫ z, macroSelf δ i z.1 ∂μ
  let Y := ∫ z, macroCross δ i z.1 ∂μ
  let a := p*b^2
  MeasurableSet E ∧ p ≤ μ.real E ∧
  (∀ z ∈ E, pathNeutral z.1 ∧ ∃ A ∈ cycles z.1.1, δ * (L:ℝ)^3 ≤ A.card ∧
    b * Real.sqrt L ≤ |pathTurns i z.1 A| ∧ hasCompensation i z.1 A) ∧
  (∀ P : Finset (Particle L), (P.card:ℝ) ≤ δ * (L:ℝ)^3 / 2 →
    let T := taggedEvent δ b i P
    p/2 * (δ/2)^P.card ≤ μ.real (T 1) ∧ μ.real (T 1) = μ.real (T (-1))) ∧
  a*L ≤ Q ∧ Q ≤ X ∧ X ≤ I ∧ a ≤ I/L ∧
  (∫ z in E, macroCross δ i z.1 ∂μ) = -Q ∧
  |X+Y| ≤ (∫ z, pathResidual i z.1 ∂μ) ∧
  (∫ z, pathResidual i z.1 ∂μ) ≤ Real.exp (-(L:ℝ)/2) ∧
  Y/L ≤ -(a/2) ∧ |Y/X+1| ≤ Real.exp (-(L:ℝ)/2)/(a*L) ∧
  I+J = (∫ z, totalTurns i z.1 ^ 2 ∂μ) ∧
  HasDerivAt F 0 0 ∧ HasDerivAt (deriv F) ((I+J)/β) 0 ∧
  I+J = β*L*helicity L U (t/U) β i ∧
  0 < I+J ∧ I+J ≤ C*Real.exp (-(L:ℝ)) ∧
  J/L ≤ -(a/2) ∧ 0 < J/I+1 ∧ J/I+1 ≤ C*Real.exp (-(L:ℝ))/(a*L)

/-- The error constant precedes s. All cutoffs precede L and all realizations
of the hopping ratio and physical inverse temperature. -/
def JointWinding : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ β = inverseTemperature U s (t/U) ∧
        Coexist U s (t/U) ∧ 1 ≤ δ * (L:ℝ)^3 / 2 ∧
        μ.real {z | ¬pathNeutral z.1} ≤ 3*C*Real.exp (-(L:ℝ)) ∧
        ∀ i : Axis, JointAxis L U t β C δ b p i

end Mott.Wind.Spec
