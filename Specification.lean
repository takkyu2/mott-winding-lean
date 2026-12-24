module

public import Winding.Statement

/-! # Public specification, independent of the proof modules

The model, sample space, integer turns, two expectations and physical
free energy are in `Winding.Observable` and `Winding.Statement`. This file
adds an equivalent displacement convention, explicit quantifiers and
a probability statement about the longest cycle. There are no placeholders.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind.Spec

variable {L n N : ℕ}

/-- Signed lifted displacement divided by the physical circumference. -/
def turns (i : Axis) (w : Word L n) (C : Finset (Particle L)) : ℝ :=
  (lift w i C : ℝ) / L

def withinCycle (i : Axis) (z : Sample L) :=
  ∑ C ∈ cycles z.2.1, turns i z.2.2.2 C ^ 2

def betweenCycles (i : Axis) (z : Sample L) :=
  ∑ C ∈ cycles z.2.1, ∑ D ∈ (cycles z.2.1).erase C,
    turns i z.2.2.2 C * turns i z.2.2.2 D

def absolutePairs (i : Axis) (z : Sample L) :=
  ∑ C ∈ cycles z.2.1, ∑ D ∈ (cycles z.2.1).erase C,
    |turns i z.2.2.2 C * turns i z.2.2.2 D|

/-- The integral over all histories, expressed as an ungrouped sum.
All the requested moments and the curvature are for this same density.
For L = 1,2 the six oriented steps are still separate edge labels. The
simple-neighbour characterization is included for side lengths ≥ 3. -/
def Finite : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β → ∀ i : Axis,
    let r := t/U
    let B := β*U
    FiniteVolume L U r β i ∧
    (3 ≤ L → ∀ x y : Site L, separation x y = 1 ↔ ∃! e : Edge L, src e = x ∧ dst e = y) ∧
    (∀ σ : Wiring (L^3), ∃ z : Sample L, z.2.1 = σ ∧ 0 < density r B z) ∧
    (∀ z : Sample L, 0 < density r B z →
      (∀ C ∈ cycles z.2.1, turns i z.2.2.2 C = (turn z.2.2.2 i C : ℝ)) ∧
      (∑ C ∈ cycles z.2.1, turns i z.2.2.2 C) = (winding z.2.2.2 i : ℝ)) ∧
    (∀ a : ℝ, Summable fun z : Sample L =>
      density r B z * Real.exp (a * ∑ C ∈ cycles z.2.1, |turns i z.2.2.2 C|)) ∧
    Summable (fun z : Sample L => density r B z * absolutePairs i z) ∧
    HasSum (fun z : Sample L => density r B z * withinCycle i z) (I L r B i) ∧
    HasSum (fun z : Sample L => density r B z * betweenCycles i z) (J L r B i) ∧
    HasSum (fun z : Sample L => density r B z * (winding z.2.2.2 i : ℝ)^2)
      (β * L * helicity L U r β i)

/-- A genuine event about one cycle, with fractions measured in particles. -/
def giant (d : ℝ) (σ : Wiring N) : Prop := ∃ C ∈ cycles σ, d*N < (C.card:ℝ)

def giantMass (L : ℕ) (r B d : ℝ) : ℝ :=
  ∑' z : Sample L, if giant d z.2.1 then density r B z else 0

def InVolume (s r a C d : ℝ) (L : ℕ) : Prop :=
  let B := beta s r
  d ≤ P₂ L r B ∧
  HasSum (fun z : Sample L => if giant d z.2.1 then density r B z else 0)
    (giantMass L r B d) ∧
  d ≤ giantMass L r B d ∧
  ∀ i : Axis,
    a * L ≤ I L r B i ∧
    0 ≤ I L r B i + J L r B i ∧
    I L r B i + J L r B i ≤ C * Real.exp (-(L:ℝ)) ∧
    J L r B i / L ≤ -(a/2) ∧
    0 ≤ J L r B i / I L r B i + 1 ∧
    J L r B i / I L r B i + 1 ≤ C * Real.exp (-(L:ℝ)) / (a * L)

/-- C is universal. The radius R, the lower bounds a and d and the volume
threshold L₀ depend only on s. In particular L₀ is independent of r. -/
def Uniform : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < a ∧ 0 < d ∧ 3 ≤ L₀ ∧
      (∀ L : ℕ, L₀ ≤ L → ∀ r : ℝ, 0 < r → r ≤ R → InVolume s r a C d L) ∧
      UniformRatio s R ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ U : ℝ, 0 < U → Coexist U s r

/-- Explicit physical-parameter formulation in which the normalization of the
helicity modulus is fixed by the second derivative of the physical free energy. -/
def Physical : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R a C d : ℝ,
    0 < R ∧ 0 < a ∧ 0 < C ∧ 0 < d ∧
    ∀ U t : ℝ, 0 < U → 0 < t → t/U ≤ R →
      let r := t/U
      let β := s*U/(2*t^2)
      let B := β*U
      0 < β ∧ 2*β*t^2/U = s ∧ Coexist U s r ∧
      (∀ᶠ L : ℕ in atTop, d ≤ giantMass L r B d ∧
        ∀ i : Axis, a ≤ I L r B i / L ∧ J L r B i / L ≤ -(a/2) ∧
          I L r B i + J L r B i = β*L*helicity L U r β i ∧
          0 ≤ helicity L U r β i ∧
          β*L*helicity L U r β i ≤ C*Real.exp (-(L:ℝ))) ∧
      ∀ i : Axis, Tendsto (fun L : ℕ => J L r B i / I L r B i) atTop (𝓝 (-1))

open Matrix NormedSpace in
/-- The untwisted Hamiltonian in physical units. The power L³ is the total particle number. -/
def hamiltonian (L : ℕ) (U t : ℝ) : Matrix (States L) (States L) ℝ :=
  U • diagonal (fun u => ∑ x : Site L, (number u x : ℝ) * (number u x - (1:ℝ)) / 2) -
    t • ∑ e : Edge L, boson (L^3) (src e) (dst e)

open Matrix in
/-- A flux φ across the torus gives the factors exp(±iφ/L) on the selected axis. -/
def magnetic (L : ℕ) (U t : ℝ) (i : Axis) (φ : ℝ) : Matrix (States L) (States L) ℂ :=
  U • diagonal (fun u => (potential u : ℂ)) -
    t • ∑ e : Edge L, phase (φ / L) (step e i) •
      (boson (L^3) (src e) (dst e)).map Complex.ofRealHom

def character (i : Axis) (φ : ℝ) (z : Sample L) : ℂ :=
  ∏ A ∈ cycles z.2.1, Complex.exp ((↑(φ * turns i z.2.2.2 A : ℝ) : ℂ) * Complex.I)

open Matrix NormedSpace in
def Identification : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β → ∀ i : Axis,
    let r := t/U
    let B := β*U
    let Zp := trace (exp (-β • hamiltonian L U t))
    let T := fun φ => trace (exp (-β • magnetic L U t i φ))
    Fintype.card (Site L) = L^3 ∧ Fintype.card (Edge L) = 6*L^3 ∧
    Nonempty (States L) ∧ Nonempty (Sample L) ∧
    hamiltonian L U t = U • H L r ∧ Zp = Z L r B ∧ 0 < Zp ∧ T 0 = (Zp:ℂ) ∧
    (∀ f : Wiring (L^3) → ℝ,
      HasSum (fun z : Sample L => density r B z * f z.2.1) (average (prob L r B) f)) ∧
    ∀ φ : ℝ, magnetic L U t i φ = U • twistedH L r i φ ∧
      (magnetic L U t i φ).IsHermitian ∧ 0 < (T φ).re ∧ ((T φ).re:ℂ) = T φ ∧
      free L U r β i φ = -Real.log (T φ).re / β ∧
      HasSum (fun z : Sample L => (density r B z : ℂ) * character i φ z) (T φ / (Zp:ℂ))

/-- All three total windings vanish. -/
def neutral (z : Sample L) : Prop := ∀ j : Axis, winding z.2.2.2 j = 0

/-- In a neutral history there are two distinct cycles with opposite signs along i. -/
def opposed (i : Axis) (z : Sample L) : Prop :=
  neutral z ∧ ∃ A ∈ cycles z.2.1, ∃ D ∈ (cycles z.2.1).erase A,
    0 < turns i z.2.2.2 A ∧ turns i z.2.2.2 D < 0

/-- The two sums are unconditioned. In particular no division by an event
probability is used in the statement about the restricted second moment. -/
def CancellationEvent : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d b K : ℝ, ∃ L₀ : ℕ,
      0 < R ∧ 0 < a ∧ 0 < d ∧ 0 < b ∧ 0 < K ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ r : ℝ, 0 < r → r ≤ R →
        let B := beta s r
        InVolume s r a C d L ∧
        (∃ p : ℝ, HasSum (fun z : Sample L => if neutral z then 0 else density r B z) p ∧
          p ≤ 3*C*Real.exp (-(L:ℝ))) ∧
        ∀ i : Axis, ∃ p q : ℝ,
          HasSum (fun z : Sample L => if opposed i z then density r B z else 0) p ∧
          HasSum (fun z : Sample L => if opposed i z then
            density r B z * withinCycle i z else 0) q ∧
          b / (L:ℝ)^3 ≤ p ∧ a/2 * L ≤ q ∧
          0 ≤ I L r B i - q ∧ I L r B i - q ≤ K * (L:ℝ)^4 * Real.exp (-(L:ℝ)) ∧
          ∃ z : Sample L, 0 < density r B z ∧ opposed i z

end Mott.Wind.Spec
