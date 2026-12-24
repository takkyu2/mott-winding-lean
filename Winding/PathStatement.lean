module

public import Winding.TimeStatement

/-! # Statement in terms of the actual hop lists, physical couplings and Gibbs integrals -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology
namespace Mott.Wind.Spec

scoped instance pathMeasurable (L : ℕ) : MeasurableSpace (Path L) := ⊤

scoped instance pathDiscrete (L : ℕ) : MeasurableSingletonClass (Path L) :=
  ⟨fun _ => trivial⟩

def pathGibbs (L : ℕ) (U t β : ℝ) : Measure (Path L) :=
  (gibbs L (t/U) (β*U)).map record

def totalTurns {L : ℕ} (i : Axis) (p : Path L) :=
  ∑ A ∈ cycles p.1, pathTurns i p A

open Matrix NormedSpace in
def magneticFree (L : ℕ) (U t β : ℝ) (i : Axis) (φ : ℝ) :=
  -Real.log (trace (exp (-β • magnetic L U t i φ))).re / β

def pathI (L : ℕ) (U t β : ℝ) (i : Axis) :=
  ∫ p, pathSelf i p ∂pathGibbs L U t β

def pathJ (L : ℕ) (U t β : ℝ) (i : Axis) :=
  ∫ p, pathCross i p ∂pathGibbs L U t β

/-- Direct finite-volume link to the free energy of the twisted physical matrix.
Each singleton mass is the iterated integral over the ordered real hop times. -/
def PathLaw : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β →
    let μ := pathGibbs L U t β
    IsProbabilityMeasure μ ∧
    (∀ p : Path L, μ.real {p} = pathMass U t β p) ∧
    (∀ σ : Wiring (L^3), μ.real {p | p.1 = σ} = prob L (t/U) (β*U) σ) ∧
    ∀ i : Axis,
      let X := pathI L U t β i
      let Y := pathJ L U t β i
      let F := magneticFree L U t β i
      X = I L (t/U) (β*U) i ∧ Y = J L (t/U) (β*U) i ∧
      MeasureTheory.Integrable (pathSelf i) μ ∧ MeasureTheory.Integrable (pathCross i) μ ∧
      MeasureTheory.Integrable (fun p => totalTurns i p ^ 2) μ ∧
      X + Y = (∫ p, totalTurns i p ^ 2 ∂μ) ∧
      HasDerivAt F 0 0 ∧ HasDerivAt (deriv F) ((X + Y) / β) 0 ∧
      X + Y = β * L * helicity L U (t/U) β i

/-- The same radius and volume threshold work for all physical realizations
of s. The strict inequalities use finite-volume support at t > 0. -/
def OrderedWQ : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < a ∧ 0 < d ∧ 3 ≤ L₀ ∧
      (∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := pathGibbs L U t β
        IsProbabilityMeasure μ ∧ d ≤ μ.real {p | giant d p.1} ∧
        ∀ i : Axis,
          let X := pathI L U t β i
          let Y := pathJ L U t β i
          a ≤ X/L ∧ (X+Y)/L = β * helicity L U (t/U) β i ∧
          0 < X+Y ∧ X+Y ≤ C*Real.exp (-(L:ℝ)) ∧
          (X+Y)/L ≤ C*s*Real.exp (-(L:ℝ)) ∧
          Y/L ≤ -(a/2) ∧ 0 < Y/X+1 ∧ Y/X+1 ≤ C*Real.exp (-(L:ℝ))/(a*L)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
        ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
          ∀ i : Axis, |pathJ L U t β i / pathI L U t β i + 1| < ε) ∧
      ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
        β = inverseTemperature U s (t/U) ∧ Coexist U s (t/U)

end Mott.Wind.Spec
