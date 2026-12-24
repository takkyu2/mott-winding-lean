module

public import Specification
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Specification using an ordinary probability measure and Bochner integrals -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology
namespace Mott.Wind.Spec

/-- The countable union of the finite word spaces has the discrete σ-algebra. -/
scoped instance sampleMeasurable (L : ℕ) : MeasurableSpace (Sample L) := ⊤

scoped instance sampleDiscrete (L : ℕ) : MeasurableSingletonClass (Sample L) :=
  ⟨fun _ => trivial⟩

/-- The Gibbs measure of the ordered words after the time variables are integrated. -/
def gibbs (L : ℕ) (r B : ℝ) : Measure (Sample L) :=
  Measure.sum fun z : Sample L => ENNReal.ofReal (density r B z) • Measure.dirac z

def IntegralLaw : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β → ∀ i : Axis,
    let r := t/U
    let B := β*U
    let μ := gibbs L r B
    let W := fun z : Sample L => (winding z.2.2.2 i : ℝ)
    IsProbabilityMeasure μ ∧
    (∀ z : Sample L, μ.real {z} = density r B z) ∧
    (∀ σ : Wiring (L^3), μ.real {z | z.2.1 = σ} = prob L r B σ) ∧
    (∀ u : ℝ, MeasureTheory.Integrable (fun z : Sample L =>
      Real.exp (u * ∑ A ∈ cycles z.2.1, |turns i z.2.2.2 A|)) μ) ∧
    MeasureTheory.Integrable (absolutePairs i) μ ∧
    MeasureTheory.Integrable (withinCycle i) μ ∧
    MeasureTheory.Integrable (betweenCycles i) μ ∧
    MeasureTheory.Integrable (fun z => (W z)^2) μ ∧
    (∫ z, withinCycle i z ∂μ) = I L r B i ∧
    (∫ z, betweenCycles i z ∂μ) = J L r B i ∧
    I L r B i + J L r B i = (∫ z, (W z)^2 ∂μ) ∧
    (∫ z, (W z)^2 ∂μ) = β * L * helicity L U r β i ∧
    (∀ φ : ℝ, MeasureTheory.Integrable (character i φ) μ ∧
      (∫ z, character i φ z ∂μ) = traceφ L U r β i φ / (Z L r B : ℂ))

/-- A single hopping-ratio radius covering the coexistence observables, both
winding bounds, the macroscopic-cycle event, and exact neutral counterflow. -/
def IntegralUniform : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d b K : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < a ∧ 0 < d ∧ 0 < b ∧ 0 < K ∧ 3 ≤ L₀ ∧
      UniformRatio s R ∧ (∀ r, 0 < r → r ≤ R → ∀ U, 0 < U → Coexist U s r) ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ r : ℝ, 0 < r → r ≤ R →
        let B := beta s r
        let μ := gibbs L r B
        IsProbabilityMeasure μ ∧ d ≤ μ.real {z | giant d z.2.1} ∧
        μ.real {z | ¬neutral z} ≤ 3*C*Real.exp (-(L:ℝ)) ∧
        ∀ i : Axis,
          let X := ∫ z, withinCycle i z ∂μ
          let Y := ∫ z, betweenCycles i z ∂μ
          let A := {z : Sample L | opposed i z}
          let Q := ∫ z in A, withinCycle i z ∂μ
          a * L ≤ X ∧ 0 ≤ X + Y ∧ X + Y ≤ C*Real.exp (-(L:ℝ)) ∧
          0 ≤ Y / X + 1 ∧ Y / X + 1 ≤ C*Real.exp (-(L:ℝ))/(a*L) ∧
          b / (L:ℝ)^3 ≤ μ.real A ∧ a/2 * L ≤ Q ∧
          0 ≤ X - Q ∧ X - Q ≤ K * (L:ℝ)^4 * Real.exp (-(L:ℝ))

end Mott.Wind.Spec
