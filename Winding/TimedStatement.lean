module

public import Winding.PathStatement
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Canonical Gibbs measure with a real time coordinate for every actual hop

Times are remaining times, so the open simplex is decreasing. The reference
measure counts permutations, labelled starting configurations and hop lists.
On the fibre over a list of length n it is product Lebesgue measure in n
variables, including unit mass for the empty list.
-/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Spec

variable {L : ℕ}

abbrev Times (p : Path L) := Fin p.2.2.length → ℝ
abbrev Timed (L : ℕ) := Σ p : Path L, Times p

def clocks (U t β : ℝ) (x : Named L) (v : List (Hop L)) : (Fin v.length → ℝ) → ℝ :=
  match v with
  | [] => fun _ => Real.exp (-β * U * potential (occupation x))
  | e :: w => fun u =>
    if x e.2 = src e.1 ∧ 0 < u 0 ∧ u 0 < β then
      Real.exp (-(β-u 0)*U*potential (occupation x)) * t *
        clocks U t (u 0) (updateLabel x e) w (fun j => u j.succ)
    else 0

def stampDensity (U t β : ℝ) (z : Timed L) : ℝ :=
  if endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 then
    (Nat.factorial (L^3) * Z L (t/U) (β*U))⁻¹ * clocks U t β z.1.2.1 z.1.2.2 z.2
  else 0

def timedBase (L : ℕ) : Measure (Timed L) :=
  Measure.sum fun p : Path L => (volume : Measure (Times p)).map (Sigma.mk p)

def timedGibbs (L : ℕ) (U t β : ℝ) : Measure (Timed L) :=
  (timedBase L).withDensity fun z => ENNReal.ofReal (stampDensity U t β z)

def timedI (L : ℕ) (U t β : ℝ) (i : Axis) :=
  ∫ z, pathSelf i z.1 ∂timedGibbs L U t β

def timedJ (L : ℕ) (U t β : ℝ) (i : Axis) :=
  ∫ z, pathCross i z.1 ∂timedGibbs L U t β

def admissible (β : ℝ) (z : Timed L) : Prop :=
  StrictAnti z.2 ∧ (∀ j, z.2 j ∈ Set.Ioo (0:ℝ) β) ∧
  legal z.1.2.1 z.1.2.2 ∧ endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 ∧
  ∀ i : Axis, (∀ A ∈ cycles z.1.1, ∃ k : ℤ, pathLift i z.1 A = L * k) ∧
    ∃ k : ℤ, (z.1.2.2.map fun e => step e.1 i).sum = L * k ∧ totalTurns i z.1 = k

def pathAbs (i : Axis) (p : Path L) :=
  ∑ A ∈ cycles p.1, ∑ D ∈ (cycles p.1).erase A, |pathTurns i p A * pathTurns i p D|

def pathExp (i : Axis) (a : ℝ) (p : Path L) :=
  Real.exp (a * ∑ A ∈ cycles p.1, |pathTurns i p A|)

def pathCharacter (i : Axis) (φ : ℝ) (p : Path L) : ℂ :=
  ∏ A ∈ cycles p.1, Complex.exp ((↑(φ * pathTurns i p A : ℝ) : ℂ) * Complex.I)

open Matrix NormedSpace in
/-- The physical density with respect to counting and Lebesgue measure.
All pointwise implications concern positive density. -/
def TimedLaw : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β →
    let μ := timedGibbs L U t β
    let f := stampDensity (L := L) U t β
    Measurable f ∧ (∀ z, 0 ≤ f z) ∧
    MeasureTheory.Integrable f (timedBase L) ∧ (∫ z, f z ∂timedBase L) = 1 ∧
    (∀ p : Path L, (∫ u : Times p, f ⟨p,u⟩) = pathMass U t β p) ∧
    IsProbabilityMeasure μ ∧ μ.map Sigma.fst = pathGibbs L U t β ∧
    (∃ z, 0 < f z) ∧
    (∀ z, 0 < f z ↔ admissible β z ∧ (0 < t ∨ z.1.2.2 = [])) ∧
    (∀ᵐ z ∂μ, admissible β z) ∧
    ∀ i : Axis,
      let X := timedI L U t β i
      let Y := timedJ L U t β i
      let F := magneticFree L U t β i
      X = I L (t/U) (β*U) i ∧ Y = J L (t/U) (β*U) i ∧
      MeasureTheory.Integrable (fun z => pathSelf i z.1) μ ∧
      MeasureTheory.Integrable (fun z => pathCross i z.1) μ ∧
      MeasureTheory.Integrable (fun z => totalTurns i z.1 ^ 2) μ ∧
      X + Y = (∫ z, totalTurns i z.1 ^ 2 ∂μ) ∧
      HasDerivAt F 0 0 ∧ HasDerivAt (deriv F) ((X + Y) / β) 0 ∧
      X + Y = β * L * helicity L U (t/U) β i ∧
      MeasureTheory.Integrable (fun z => pathAbs i z.1) μ ∧
      (∀ a, MeasureTheory.Integrable (fun z => pathExp i a z.1) μ) ∧
      ∀ φ, MeasureTheory.Integrable (fun z => pathCharacter i φ z.1) μ ∧
        (∫ z, pathCharacter i φ z.1 ∂μ) =
          trace (exp (-β • magnetic L U t i φ)) / (Z L (t/U) (β*U) : ℂ)

/-- Uniform per-cycle winding and coexistence on the continuous-time
real-timestamp Gibbs space. -/
def TimedWQ : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < a ∧ 0 < d ∧ 3 ≤ L₀ ∧
      (∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
        2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ d ≤ μ.real {z | giant d z.1.1} ∧
        ∀ i : Axis,
          let X := timedI L U t β i
          let Y := timedJ L U t β i
          a ≤ X/L ∧ (X+Y)/L = β * helicity L U (t/U) β i ∧
          0 < X+Y ∧ X+Y ≤ C*Real.exp (-(L:ℝ)) ∧
          (X+Y)/L ≤ C*s*Real.exp (-(L:ℝ)) ∧
          Y/L ≤ -(a/2) ∧ 0 < Y/X+1 ∧ Y/X+1 ≤ C*Real.exp (-(L:ℝ))/(a*L)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
        ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
          ∀ i : Axis, |timedJ L U t β i / timedI L U t β i + 1| < ε) ∧
      ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
        β = inverseTemperature U s (t/U) ∧ Coexist U s (t/U)

end Mott.Wind.Spec
