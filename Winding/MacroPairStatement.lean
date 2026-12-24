module

public import Winding.MacroStatement
public import Winding.TimedEventStatement

/-! # Macroscopic first index and all other cycles in the ordered cross term -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter MeasureTheory
namespace Mott.Wind.Spec
set_option synthInstance.maxSize 512

variable {L : ℕ}

def macroCross (δ : ℝ) (i : Axis) (p : Path L) : ℝ :=
  ∑ A ∈ (cycles p.1).filter (fun A => δ * (L:ℝ)^3 ≤ A.card),
    ∑ B ∈ (cycles p.1).erase A, pathTurns i p A * pathTurns i p B

def macroOpposed (L : ℕ) (δ b : ℝ) (i : Axis) :=
  macroEvent L δ b i ∩ {z | pathOpposed i z.1}

/-- An inverse-volume probability, a linear contribution from macroscopic cycles
alone and exact cancellation against all the other cycles on this event. -/
def MacroPair : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p a : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 0 < a ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧ ∀ i : Axis,
          let A := macroOpposed L δ b i
          let Q := ∫ z in A, macroSelf δ i z.1 ∂μ
          MeasurableSet A ∧ p / (L:ℝ)^3 ≤ μ.real A ∧ a * L ≤ Q ∧
          MeasureTheory.IntegrableOn (fun z => macroCross δ i z.1) A μ ∧
          (∫ z in A, macroCross δ i z.1 ∂μ) = -Q

end Mott.Wind.Spec
