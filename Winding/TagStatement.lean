module

public import Winding.TimedEventStatement

/-! # Macroscopic winding seen by particles specified before drawing the history -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Spec
set_option synthInstance.maxSize 512

open MeasureTheory
variable {L : ℕ}

/-- The labels in P all belong to one cycle. With sign 1 or -1 this
specifies the orientation of its lifted winding in direction i. -/
def tagged (δ b : ℝ) (i : Axis) (P : Finset (Particle L)) (u : ℝ) (q : Path L) : Prop :=
  pathNeutral q ∧ ∃ A ∈ cycles q.1, P ⊆ A ∧ δ * (L:ℝ)^3 ≤ A.card ∧
    b * Real.sqrt L ≤ u * pathTurns i q A

def taggedEvent (δ b : ℝ) (i : Axis) (P : Finset (Particle L)) (u : ℝ) : Set (Timed L) :=
  {z | tagged δ b i P u z.1}

/-- Each orientation has the same probability. A prescribed finite group of
labels belongs to a single winding macroscopic cycle with probability bounded
below uniformly in the side and the entire small hopping interval. -/
def TaggedWinding : Prop :=
  ∃ s₀ : ℝ, 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧
        1 ≤ δ * (L:ℝ)^3 / 2 ∧ ∀ (i : Axis) (P : Finset (Particle L)),
          let F := taggedEvent δ b i P
          MeasurableSet (F 1) ∧ MeasurableSet (F (-1)) ∧
          μ.real (F 1) = μ.real (F (-1)) ∧
          (P.Nonempty → Disjoint (F 1) (F (-1))) ∧
          ((P.card : ℝ) ≤ δ * (L:ℝ)^3 / 2 →
            p * (δ/2)^P.card ≤ μ.real (F 1))

/-- Fix a nonzero number k of tags before taking large volumes. The
mass and winding cutoffs, and the small hopping interval, work for every k. -/
def FixedTags : Prop :=
  ∃ s₀ : ℝ, 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R δ b : ℝ, 0 < R ∧ 0 < δ ∧ 0 < b ∧
      ∀ k : ℕ, 0 < k → ∃ p : ℝ, ∃ L₀ : ℕ, 0 < p ∧ 3 ≤ L₀ ∧
        ∀ L : ℕ, L₀ ≤ L → (∃ P : Finset (Particle L), P.card = k) ∧
          ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
            let μ := timedGibbs L U t β
            IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧
            ∀ (i : Axis) (P : Finset (Particle L)), P.card = k →
              let F := taggedEvent δ b i P
              Disjoint (F 1) (F (-1)) ∧
              p ≤ μ.real (F 1) ∧ p ≤ μ.real (F (-1)) ∧
              μ.real (F 1) = μ.real (F (-1)) ∧
              μ.real (F 1 ∪ F (-1)) = 2 * μ.real (F 1)

end Mott.Wind.Spec
