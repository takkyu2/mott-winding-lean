module

public import Winding.Observable
public import Mott.Schur

/-! # Specification in physical units

This module depends only on the model, its observables, and Mathlib.
No extra assumptions are postulated. -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace Filter
open scoped Topology

namespace Mott.Wind

/-- `t = U*r`, with the physical inverse temperature kept separate from B. -/
def inverseTemperature (U s r : ℝ) := s / (2 * U * r ^ 2)

def traceφ (L : ℕ) (U r β : ℝ) (i : Axis) (φ : ℝ) : ℂ :=
  trace (exp (-β • (U • twistedH L r i φ)))

def free (L : ℕ) (U r β : ℝ) (i : Axis) (φ : ℝ) : ℝ :=
  -Real.log (traceφ L U r β i φ).re / β

/-- Total twist across the torus, so the phase per forward hop is φ/L. -/
def helicity (L : ℕ) (U r β : ℝ) (i : Axis) : ℝ :=
  (L : ℝ) ^ 2 * deriv (deriv (free L U r β i)) 0 / (L : ℝ) ^ 3

def FiniteVolume (L : ℕ) (U r β : ℝ) (i : Axis) : Prop :=
  let B := β * U
  0 < Z L r B ∧
  (∀ x : Site L, ∃ u : States L, number u x = L ^ 3) ∧
  (∀ z : Sample L, 0 ≤ density r B z) ∧ HasSum (density (L := L) r B) 1 ∧
  (∀ σ : Wiring (L ^ 3),
    HasSum (fun n => ∑ x : Named L, ∑ w : Word L n, mass r B (σ, x, w))
      (prob L r B σ)) ∧
  (∀ n (h : History L n), mass r B h ≠ 0 →
    (∀ C ∈ cycles h.1, lift h.2.2 i C = L * turn h.2.2 i C) ∧
    (∑ C ∈ cycles h.1, turn h.2.2 i C) = winding h.2.2 i ∧
    (∑ C ∈ cycles h.1, |(turn h.2.2 i C : ℝ)|) ≤ hops h.2.2) ∧
  HasSum (fun z : Sample L => density r B z * selfTerm i z.2) (I L r B i) ∧
  HasSum (fun z : Sample L => density r B z * crossTerm i z.2) (J L r B i) ∧
  (∀ φ, 0 < (traceφ L U r β i φ).re ∧
    ((traceφ L U r β i φ).re : ℂ) = traceφ L U r β i φ ∧
    HasSum (fun n => ∑ h : History L n, (mass r B h : ℂ) * phase φ (winding h.2.2 i))
      (traceφ L U r β i φ / (Z L r B : ℂ))) ∧
  HasDerivAt (free L U r β i) 0 0 ∧
  HasDerivAt (deriv (free L U r β i)) (W₂ L r B i / β) 0 ∧
  I L r B i + J L r B i = W₂ L r B i ∧
  W₂ L r B i = β * L * helicity L U r β i ∧
  helicity L U r β i = U * stiffness L r B i

def Coexist (U s r : ℝ) : Prop :=
  let β := inverseTemperature U s r
  let t := U * r
  let B := β * U
  0 < β ∧ t / U = r ∧ 2 * β * t ^ 2 / U = s ∧ B = beta s r ∧
  (∀ L : ℕ, 3 ≤ L → ∀ i : Axis, FiniteVolume L U r β i) ∧
  0 < liminf (fun L : ℕ => P₂ L r B) atTop ∧
  (∃ D : ℝ, 0 < D ∧ ∀ L : ℕ, 3 ≤ L → ‖densityOperator L r B‖ ≤ D) ∧
  Tendsto (fun L : ℕ => ‖densityOperator L r B‖ / (L : ℝ)^3) atTop (𝓝 0) ∧
  (∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ L : ℕ, 3 ≤ L →
    (∀ x y : Site L, |G r B x y| ≤ D * Real.exp (-d * separation x y)) ∧
    ∀ i : Axis, 0 ≤ helicity L U r β i ∧ helicity L U r β i ≤ D * Real.exp (-d * L))

def Bounds (s r a C c : ℝ) (L : ℕ) (i : Axis) : Prop :=
  let B := beta s r
  a ≤ I L r B i / L ∧
  0 ≤ (I L r B i + J L r B i) / L ∧
  (I L r B i + J L r B i) / L ≤ C * s * Real.exp (-c * L)

def UniformRatio (s R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ R →
    ∀ i : Axis, |J L r (beta s r) i / I L r (beta s r) i + 1| < ε

/-- The constants C,c are chosen before s. All sufficiently large integer
side lengths and all ratios in the specified interval are simultaneous. -/
def WQ : Prop :=
  ∃ C c s₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a : ℝ, 0 < R ∧ 0 < a ∧
      (∀ᶠ L : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ R → ∀ i : Axis, Bounds s r a C c L i) ∧
      UniformRatio s R ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ U : ℝ, 0 < U → Coexist U s r

/-- The fixed-parameter target uses eventual inequalities even when the
sequence of intensive self terms has no finite limit. -/
def W3 : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R : ℝ, 0 < R ∧
    ∀ r : ℝ, 0 < r → r ≤ R →
      (∀ U : ℝ, 0 < U → Coexist U s r) ∧
      ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧
        (∀ᶠ L : ℕ in atTop, ∀ i : Axis, Bounds s r a C c L i ∧
          J L r (beta s r) i / L ≤ -(a / 2)) ∧
        ∀ i : Axis, Tendsto
          (fun L : ℕ => J L r (beta s r) i / I L r (beta s r) i) atTop (𝓝 (-1))

end Mott.Wind
