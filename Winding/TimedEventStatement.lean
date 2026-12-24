module

public import Winding.TimedStatement

/-! # Two distinct cycles of opposite sign under the common real-time Gibbs measure -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Spec
set_option synthInstance.maxSize 512

variable {L : ℕ}

def pathNeutral (p : Path L) := ∀ j : Axis, totalTurns j p = 0

def pathOpposed (i : Axis) (p : Path L) :=
  pathNeutral p ∧ ∃ A ∈ cycles p.1, ∃ B ∈ (cycles p.1).erase A,
    0 < pathTurns i p A ∧ pathTurns i p B < 0

/-- The restricted integrals include the probability of the event. They
cancel exactly. The discarded part of each integral is exponentially small
up to a fixed power. Each of the bounds is simultaneous in physical units. -/
def TimedCancellation : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d b K : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < a ∧ 0 < d ∧ 0 < b ∧ 0 < K ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧
        d ≤ P₂ L (t/U) (β*U) ∧ d ≤ μ.real {z | giant d z.1.1} ∧
        μ.real {z | ¬pathNeutral z.1} ≤ 3*C*Real.exp (-(L:ℝ)) ∧
        ∀ i : Axis,
          let X := timedI L U t β i
          let Y := timedJ L U t β i
          let A := {z : Timed L | pathOpposed i z.1}
          let Q := ∫ z in A, pathSelf i z.1 ∂μ
          let D := ∫ z in A, pathCross i z.1 ∂μ
          a * L ≤ X ∧ 0 < X + Y ∧ X + Y ≤ C*Real.exp (-(L:ℝ)) ∧
          Y/L ≤ -(a/2) ∧ 0 < Y/X+1 ∧ Y/X+1 ≤ C*Real.exp (-(L:ℝ))/(a*L) ∧
          MeasurableSet A ∧ b/(L:ℝ)^3 ≤ μ.real A ∧ a/2*L ≤ Q ∧ D = -Q ∧
          0 ≤ X-Q ∧ X-Q ≤ K*(L:ℝ)^4*Real.exp (-(L:ℝ)) ∧
          |Y-D| ≤ (K+C)*(L:ℝ)^4*Real.exp (-(L:ℝ))

/-- Restrict both moments to the *same* histories with a macroscopic
cycle. The integrals include the probability of the restriction. The
large cycle is not required to be one of the two winding cycles. -/
def OnGiant (L : ℕ) (μ : Measure (Timed L)) (i : Axis) (a d b C K : ℝ) : Prop :=
  let G := {z : Timed L | giant d z.1.1}
  let A := G ∩ {z : Timed L | pathOpposed i z.1}
  let X := ∫ z in G, pathSelf i z.1 ∂μ
  let Y := ∫ z in G, pathCross i z.1 ∂μ
  let Q := ∫ z in A, pathSelf i z.1 ∂μ
  let D := ∫ z in A, pathCross i z.1 ∂μ
  a*L ≤ X ∧ X+Y = (∫ z in G, totalTurns i z.1 ^ 2 ∂μ) ∧
  0 ≤ X+Y ∧ X+Y ≤ C*Real.exp (-(L:ℝ)) ∧
  Y/L ≤ -(a/2) ∧ 0 ≤ Y/X+1 ∧ Y/X+1 ≤ C*Real.exp (-(L:ℝ))/(a*L) ∧
  MeasurableSet A ∧ b/(L:ℝ)^3 ≤ μ.real A ∧ a/2*L ≤ Q ∧ D = -Q ∧
  0 ≤ X-Q ∧ X-Q ≤ K*(L:ℝ)^4*Real.exp (-(L:ℝ)) ∧
  |Y-D| ≤ (K+C)*(L:ℝ)^4*Real.exp (-(L:ℝ))

def GiantCancellation : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d b K : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < a ∧ 0 < d ∧ 0 < b ∧ 0 < K ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧
        d ≤ P₂ L (t/U) (β*U) ∧ d ≤ μ.real {z | giant d z.1.1} ∧
        ∀ i : Axis, OnGiant L μ i a d b C K

end Mott.Wind.Spec
