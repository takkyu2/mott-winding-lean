module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Nat.Dist
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Data.EReal.Basic

/-! # Per-cycle winding and counterflow cancellation in the 3D Bose–Hubbard model

Independent specification of the three-dimensional canonical unit-filling
Bose–Hubbard model (with no occupation cutoff and no external bath), its
labelled path-integral measures (discrete words, pure Duhamel hop lists, and
continuous-time real hop timestamps), per-cycle winding observables, and all
twenty-five comparison targets in `MottWinding`.
-/

@[expose] public section
noncomputable section

open Classical Finset Equiv

namespace MottWinding

abbrev Wiring (N : ℕ) := Perm (Fin N)
variable {N : ℕ}

/-- The orbit of a single particle label, including fixed points. -/
def orbit (σ : Wiring N) (i : Fin N) : Finset (Fin N) := univ.filter (σ.SameCycle i)

/-- Same-cycle probability for two distinct labels sampled uniformly without replacement. -/
def pair (σ : Wiring N) : ℝ :=
  (∑ i, (((orbit σ i).erase i).card : ℝ)) / (N * ((N : ℝ) - 1))

def average (p : Wiring N → ℝ) (f : Wiring N → ℝ) : ℝ := ∑ σ, p σ * f σ

open Matrix NormedSpace

section Basis
abbrev Config (S : Type) (N : ℕ) := Fin N → S

/-- All site-occupation configurations with canonical total particle number N. -/
def Occ (S : Type) [Fintype S] (N : ℕ) := {n : S → ℕ // ∑ a, n a = N}

variable {S : Type} [Fintype S] {N : ℕ}
def number (u : Occ S N) (a : S) : ℕ := u.1 a
theorem number_sum (u : Occ S N) : ∑ a, number u a = N := u.2
theorem number_le (u : Occ S N) (a : S) : number u a ≤ N :=
  (single_le_sum (f := number u) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq (number_sum u)
@[ext] theorem occ_ext {u v : Occ S N} (h : ∀ a, number u a = number v a) :
    u = v := Subtype.ext (funext h)
instance occFintype : Fintype (Occ S N) :=
  Fintype.ofInjective (fun u a => (⟨number u a, Nat.lt_succ_of_le (number_le u a)⟩ : Fin (N+1)))
    (fun _ _ h => occ_ext fun a => congrArg Fin.val (congrFun h a))
instance occDecidableEq : DecidableEq (Occ S N) := Classical.typeDecidableEq _

variable [DecidableEq S]
def occupation (x : Config S N) : Occ S N :=
  ⟨fun a => Fintype.card {i // x i = a}, by
    rw [← Fintype.card_sigma, Fintype.card_congr (sigmaFiberEquiv x), Fintype.card_fin]⟩

/-- Occupation transition relation for a single hop (the amplitude vanishes on an empty source). -/
def Moves {S : Type} [Fintype S] [DecidableEq S] {N : ℕ} (a b : S) (u v : Occ S N) : Prop :=
  ∀ z, number v z + (if a = z then 1 else 0) = number u z + (if b = z then 1 else 0)

/-- Matrix element of b†_b b_a in the normalized occupation-number basis. -/
def boson (N : ℕ) (a b : S) : Matrix (Occ S N) (Occ S N) ℝ :=
  .of fun u v => if Moves a b u v then Real.sqrt (number u a * (number v b : ℝ)) else 0

/-- Labelled-configuration hopping matrix, summed over all individual particles. -/
def move (N : ℕ) (a b : S) : Matrix (Config S N) (Config S N) ℝ :=
  .of fun x y => ∑ i, if x i = a ∧ Function.update x i b = y then 1 else 0

/-- Labelled trace closed by the permutation σ; distinct particles may coincide at the cut. -/
def insertedTrace {S : Type} [Fintype S] {N : ℕ}
    (K : Matrix (Config S N) (Config S N) ℝ) (σ : Wiring N) : ℝ := ∑ x, K x (x ∘ σ)
end Basis

abbrev Axis := Fin 3
abbrev Site (L : ℕ) := Axis → Fin L
abbrev Edge (L : ℕ) := Site L × Axis × Bool
abbrev States (L : ℕ) := Occ (Site L) (L ^ 3)
abbrev Named (L : ℕ) := Config (Site L) (L ^ 3)

variable {L : ℕ}
def ahead (x : Site L) (i : Axis) : Site L := Function.update x i (finRotate L (x i))
def src (e : Edge L) : Site L := if e.2.2 then e.1 else ahead e.1 e.2.1
def dst (e : Edge L) : Site L := if e.2.2 then ahead e.1 e.2.1 else e.1
def step (e : Edge L) (i : Axis) : ℤ := if e.2.1 = i then (if e.2.2 then 1 else -1) else 0
def separation (x y : Site L) : ℕ :=
  ∑ i, min (Nat.dist (x i).val (y i).val) (L - Nat.dist (x i).val (y i).val)
def potential {S : Type} [Fintype S] {N : ℕ} (u : Occ S N) : ℝ :=
  ∑ a, (number u a : ℝ) * ((number u a : ℝ) - 1) / 2
def H (L : ℕ) (r : ℝ) : Matrix (States L) (States L) ℝ :=
  diagonal potential - r • ∑ e : Edge L, boson (L ^ 3) (src e) (dst e)
def labelledH (L : ℕ) (r : ℝ) : Matrix (Named L) (Named L) ℝ :=
  diagonal (fun x => potential (occupation x)) - r • ∑ e : Edge L, move (L ^ 3) (src e) (dst e)
def thermal (L : ℕ) (r β : ℝ) : Matrix (States L) (States L) ℝ := exp (-β • H L r)
def labelledThermal (L : ℕ) (r β : ℝ) : Matrix (Named L) (Named L) ℝ := exp (-β • labelledH L r)
def Z (L : ℕ) (r β : ℝ) : ℝ := trace (thermal L r β)

/-- One-body correlation function G(x, y) = ⟨b†_x b_y⟩. -/
def G (r β : ℝ) (x y : Site L) : ℝ := trace (thermal L r β * boson (L ^ 3) y x) / Z L r β
def prob (L : ℕ) (r β : ℝ) (σ : Wiring (L ^ 3)) : ℝ :=
  insertedTrace (labelledThermal L r β) σ / (Nat.factorial (L ^ 3) * Z L r β)
def P₂ (L : ℕ) (r β : ℝ) : ℝ := average (prob L r β) pair
def beta (s r : ℝ) : ℝ := s / (2 * r ^ 2)
def offset (L : ℕ) (β : ℝ) : ℝ := β * ((L ^ 3 : ℕ) : ℝ) ^ 2
def stay (β : ℝ) (x : Named L) : ℝ := offset L β - β * potential (occupation x)

abbrev Event (L : ℕ) := Option (Edge L × Fin (L ^ 3))
abbrev Word (L n : ℕ) := Fin n → Event L
abbrev History (L n : ℕ) := Wiring (L ^ 3) × Named L × Word L n

section WordData
variable {n : ℕ}
def advance (x : Named L) (e : Event L) : Named L :=
  e.elim x fun p => Function.update x p.2 (dst p.1)
def rate (r β : ℝ) (x : Named L) (e : Event L) : ℝ :=
  e.elim (stay β x) fun p => if x p.2 = src p.1 then β * r else 0
def finish (x : Named L) (w : Word L n) : Named L := (List.ofFn w).foldl advance x
def weight (r β : ℝ) (x : Named L) (w : Word L n) : ℝ :=
  (List.ofFn w).foldr (fun e f y => rate r β y e * f (advance y e)) (fun _ => (1 : ℝ)) x
def raw (r β : ℝ) (h : History L n) : ℝ :=
  if finish h.2.1 h.2.2 = h.2.1 ∘ h.1 then (n.factorial : ℝ)⁻¹ * weight r β h.2.1 h.2.2 else 0
def mass (r β : ℝ) (h : History L n) : ℝ :=
  Real.exp (-(offset L β)) * raw r β h / (Nat.factorial (L ^ 3) * Z L r β)

/-- Signed crossing of the periodic torus seam between L − 1 and 0 along axis i. -/
def across (e : Edge L) (i : Axis) : ℤ := if (e.1 i).val + 1 = L then step e i else 0
def increment (e : Event L) (i : Axis) : ℤ := e.elim 0 fun p => step p.1 i
def crossing (e : Event L) (i : Axis) : ℤ := e.elim 0 fun p => across p.1 i
def winding (w : Word L n) (i : Axis) : ℤ := ∑ j, crossing (w j) i
def displacement (w : Word L n) (i : Axis) : ℤ := ∑ j, increment (w j) i
def hops (w : Word L n) : ℕ := ∑ j, if (w j).isSome then 1 else 0
def phase (a : ℝ) (d : ℤ) : ℂ := Complex.exp ((↑(a * d : ℝ) : ℂ) * Complex.I)

/-- Peierls-twisted Hamiltonian with total boundary flux φ (phase φ / L per forward hop along axis i). -/
def twistedH (L : ℕ) (r : ℝ) (i : Axis) (φ : ℝ) : Matrix (States L) (States L) ℂ :=
  diagonal (fun u => (potential u : ℂ)) -
    (r : ℂ) • ∑ e : Edge L, phase (φ / L) (step e i) •
      (boson (L ^ 3) (src e) (dst e)).map Complex.ofRealHom
def twistedZ (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) : ℂ := trace (exp (-β • twistedH L r i φ))
def W₂ (L : ℕ) (r β : ℝ) (i : Axis) : ℝ :=
  ∑' n, ∑ h : History L n, mass r β h * (winding h.2.2 i : ℝ) ^ 2
def freeEnergy (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) : ℝ :=
  -Real.log (twistedZ L r β i φ).re / β
def stiffness (L : ℕ) (r β : ℝ) (i : Axis) : ℝ :=
  (L : ℝ) ^ 2 * W₂ L r β i / (β * (L : ℝ) ^ 3)
end WordData

/-- One-body density operator on complex ℓ²(Site L), equipped with its induced operator norm. -/
def densityOperator (L : ℕ) (r β : ℝ) :
    EuclideanSpace ℂ (Site L) →L[ℂ] EuclideanSpace ℂ (Site L) :=
  (Matrix.toEuclideanLin (Matrix.of fun x y : Site L => (G r β x y : ℂ))).toContinuousLinearMap

section Wind
open Filter
open scoped Topology
abbrev Particle (L : ℕ) := Fin (L ^ 3)
abbrev Sample (L : ℕ) := Σ n, History L n
variable {L n N : ℕ}

/-- Finset of distinct orbits of σ, including fixed points. -/
def cycles (σ : Wiring N) := univ.image (orbit σ)
def part (u : Event L → ℤ) (j : Particle L) (e : Event L) : ℤ :=
  e.elim 0 fun p => if j = p.2 then u e else 0
def signedHops (w : Word L n) (i : Axis) (j : Particle L) : ℤ :=
  ∑ k, part (fun e => increment e i) j (w k)
def seamHops (w : Word L n) (i : Axis) (j : Particle L) : ℤ :=
  ∑ k, part (fun e => crossing e i) j (w k)
def lift (w : Word L n) (i : Axis) (C : Finset (Particle L)) : ℤ := ∑ j ∈ C, signedHops w i j
def turn (w : Word L n) (i : Axis) (C : Finset (Particle L)) : ℤ := ∑ j ∈ C, seamHops w i j
def selfTerm (i : Axis) (h : History L n) : ℝ :=
  ∑ C ∈ cycles h.1, (turn h.2.2 i C : ℝ) ^ 2
def crossTerm (i : Axis) (h : History L n) : ℝ :=
  ∑ C ∈ cycles h.1, ∑ D ∈ (cycles h.1).erase C, (turn h.2.2 i C : ℝ) * turn h.2.2 i D
def density (r B : ℝ) (z : Sample L) : ℝ := mass r B z.2
def block (r B : ℝ) (f : ∀ {n}, History L n → ℝ) (n : ℕ) : ℝ := ∑ h : History L n, mass r B h * f h
def I (L : ℕ) (r B : ℝ) (i : Axis) : ℝ := ∑' n, block (L := L) r B (selfTerm i) n
def J (L : ℕ) (r B : ℝ) (i : Axis) : ℝ := ∑' n, block (L := L) r B (crossTerm i) n

open Matrix NormedSpace
def inverseTemperature (U s r : ℝ) := s / (2 * U * r ^ 2)
def traceφ (L : ℕ) (U r β : ℝ) (i : Axis) (φ : ℝ) : ℂ :=
  trace (exp (-β • (U • twistedH L r i φ)))
def free (L : ℕ) (U r β : ℝ) (i : Axis) (φ : ℝ) : ℝ := -Real.log (traceφ L U r β i φ).re / β
def helicity (L : ℕ) (U r β : ℝ) (i : Axis) : ℝ :=
  (L : ℝ) ^ 2 * deriv (deriv (free L U r β i)) 0 / (L : ℝ) ^ 3

def FiniteVolume (L : ℕ) (U r β : ℝ) (i : Axis) : Prop :=
  let B := β * U
  0 < Z L r B ∧ (∀ x : Site L, ∃ u : States L, number u x = L ^ 3) ∧
  (∀ z : Sample L, 0 ≤ density r B z) ∧ HasSum (density (L := L) r B) 1 ∧
  (∀ σ : Wiring (L ^ 3),
    HasSum (fun n => ∑ x : Named L, ∑ w : Word L n, mass r B (σ, x, w)) (prob L r B σ)) ∧
  (∀ n (h : History L n), mass r B h ≠ 0 →
    (∀ C ∈ cycles h.1, lift h.2.2 i C = L * turn h.2.2 i C) ∧
    (∑ C ∈ cycles h.1, turn h.2.2 i C) = winding h.2.2 i ∧
    (∑ C ∈ cycles h.1, |(turn h.2.2 i C : ℝ)|) ≤ hops h.2.2) ∧
  HasSum (fun z : Sample L => density r B z * selfTerm i z.2) (I L r B i) ∧
  HasSum (fun z : Sample L => density r B z * crossTerm i z.2) (J L r B i) ∧
  (∀ φ, 0 < (traceφ L U r β i φ).re ∧ ((traceφ L U r β i φ).re : ℂ) = traceφ L U r β i φ ∧
    HasSum (fun n => ∑ h : History L n, (mass r B h : ℂ) * phase φ (winding h.2.2 i))
      (traceφ L U r β i φ / (Z L r B : ℂ))) ∧
  HasDerivAt (free L U r β i) 0 0 ∧ HasDerivAt (deriv (free L U r β i)) (W₂ L r B i / β) 0 ∧
  I L r B i + J L r B i = W₂ L r B i ∧ W₂ L r B i = β * L * helicity L U r β i ∧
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
  a ≤ I L r B i / L ∧ 0 ≤ (I L r B i + J L r B i) / L ∧
  (I L r B i + J L r B i) / L ≤ C * s * Real.exp (-c * L)

def UniformRatio (s R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ R →
    ∀ i : Axis, |J L r (beta s r) i / I L r (beta s r) i + 1| < ε

def WQ : Prop :=
  ∃ C c s₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a : ℝ, 0 < R ∧ 0 < a ∧
      (∀ᶠ L : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ R → ∀ i : Axis, Bounds s r a C c L i) ∧
      UniformRatio s R ∧ ∀ r : ℝ, 0 < r → r ≤ R → ∀ U : ℝ, 0 < U → Coexist U s r

def W3 : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R : ℝ, 0 < R ∧
    ∀ r : ℝ, 0 < r → r ≤ R →
      (∀ U : ℝ, 0 < U → Coexist U s r) ∧
      ∃ a C c : ℝ, 0 < a ∧ 0 < C ∧ 0 < c ∧
        (∀ᶠ L : ℕ in atTop, ∀ i : Axis, Bounds s r a C c L i ∧ J L r (beta s r) i / L ≤ -(a / 2)) ∧
        ∀ i : Axis, Tendsto (fun L : ℕ => J L r (beta s r) i / I L r (beta s r) i) atTop (𝓝 (-1))
end Wind

section Spec
open Filter MeasureTheory
open scoped Topology ENNReal
set_option synthInstance.maxSize 512
variable {L n N : ℕ}

def turns (i : Axis) (w : Word L n) (C : Finset (Particle L)) : ℝ := (lift w i C : ℝ) / L
def withinCycle (i : Axis) (z : Sample L) := ∑ C ∈ cycles z.2.1, turns i z.2.2.2 C ^ 2
def betweenCycles (i : Axis) (z : Sample L) :=
  ∑ C ∈ cycles z.2.1, ∑ D ∈ (cycles z.2.1).erase C, turns i z.2.2.2 C * turns i z.2.2.2 D
def absolutePairs (i : Axis) (z : Sample L) :=
  ∑ C ∈ cycles z.2.1, ∑ D ∈ (cycles z.2.1).erase C, |turns i z.2.2.2 C * turns i z.2.2.2 D|

def Finite : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β → ∀ i : Axis,
    let r := t/U; let B := β*U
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
    HasSum (fun z : Sample L => density r B z * (winding z.2.2.2 i : ℝ)^2) (β * L * helicity L U r β i)

def giant (d : ℝ) (σ : Wiring N) : Prop := ∃ C ∈ cycles σ, d*N < (C.card:ℝ)
def giantMass (L : ℕ) (r B d : ℝ) : ℝ := ∑' z : Sample L, if giant d z.2.1 then density r B z else 0

def InVolume (s r a C d : ℝ) (L : ℕ) : Prop :=
  let B := beta s r
  d ≤ P₂ L r B ∧ HasSum (fun z : Sample L => if giant d z.2.1 then density r B z else 0) (giantMass L r B d) ∧
  d ≤ giantMass L r B d ∧ ∀ i : Axis,
    a * L ≤ I L r B i ∧ 0 ≤ I L r B i + J L r B i ∧ I L r B i + J L r B i ≤ C * Real.exp (-(L:ℝ)) ∧
    J L r B i / L ≤ -(a/2) ∧ 0 ≤ J L r B i / I L r B i + 1 ∧
    J L r B i / I L r B i + 1 ≤ C * Real.exp (-(L:ℝ)) / (a * L)

def Uniform : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d : ℝ, ∃ L₀ : ℕ, 0 < R ∧ 0 < a ∧ 0 < d ∧ 3 ≤ L₀ ∧
      (∀ L : ℕ, L₀ ≤ L → ∀ r : ℝ, 0 < r → r ≤ R → InVolume s r a C d L) ∧
      UniformRatio s R ∧ ∀ r : ℝ, 0 < r → r ≤ R → ∀ U : ℝ, 0 < U → Coexist U s r

def Physical : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R a C d : ℝ, 0 < R ∧ 0 < a ∧ 0 < C ∧ 0 < d ∧
    ∀ U t : ℝ, 0 < U → 0 < t → t/U ≤ R →
      let r := t/U; let β := s*U/(2*t^2); let B := β*U
      0 < β ∧ 2*β*t^2/U = s ∧ Coexist U s r ∧
      (∀ᶠ L : ℕ in atTop, d ≤ giantMass L r B d ∧ ∀ i : Axis,
        a ≤ I L r B i / L ∧ J L r B i / L ≤ -(a/2) ∧ I L r B i + J L r B i = β*L*helicity L U r β i ∧
        0 ≤ helicity L U r β i ∧ β*L*helicity L U r β i ≤ C*Real.exp (-(L:ℝ))) ∧
      ∀ i : Axis, Tendsto (fun L : ℕ => J L r B i / I L r B i) atTop (𝓝 (-1))

open Matrix NormedSpace in
def hamiltonian (L : ℕ) (U t : ℝ) : Matrix (States L) (States L) ℝ :=
  U • diagonal (fun u => ∑ x : Site L, (number u x : ℝ) * (number u x - (1:ℝ)) / 2) -
    t • ∑ e : Edge L, boson (L^3) (src e) (dst e)

open Matrix in
def magnetic (L : ℕ) (U t : ℝ) (i : Axis) (φ : ℝ) : Matrix (States L) (States L) ℂ :=
  U • diagonal (fun u => (potential u : ℂ)) -
    t • ∑ e : Edge L, phase (φ / L) (step e i) • (boson (L^3) (src e) (dst e)).map Complex.ofRealHom

def character (i : Axis) (φ : ℝ) (z : Sample L) : ℂ :=
  ∏ A ∈ cycles z.2.1, Complex.exp ((↑(φ * turns i z.2.2.2 A : ℝ) : ℂ) * Complex.I)

open Matrix NormedSpace in
def Identification : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β → ∀ i : Axis,
    let r := t/U; let B := β*U
    let Zp := trace (exp (-β • hamiltonian L U t))
    let T := fun φ => trace (exp (-β • magnetic L U t i φ))
    Fintype.card (Site L) = L^3 ∧ Fintype.card (Edge L) = 6*L^3 ∧
    Nonempty (States L) ∧ Nonempty (Sample L) ∧
    hamiltonian L U t = U • H L r ∧ Zp = Z L r B ∧ 0 < Zp ∧ T 0 = (Zp:ℂ) ∧
    (∀ f : Wiring (L^3) → ℝ, HasSum (fun z : Sample L => density r B z * f z.2.1) (average (prob L r B) f)) ∧
    ∀ φ : ℝ, magnetic L U t i φ = U • twistedH L r i φ ∧ (magnetic L U t i φ).IsHermitian ∧
      0 < (T φ).re ∧ ((T φ).re:ℂ) = T φ ∧ free L U r β i φ = -Real.log (T φ).re / β ∧
      HasSum (fun z : Sample L => (density r B z : ℂ) * character i φ z) (T φ / (Zp:ℂ))

def neutral (z : Sample L) : Prop := ∀ j : Axis, winding z.2.2.2 j = 0
def opposed (i : Axis) (z : Sample L) : Prop :=
  neutral z ∧ ∃ A ∈ cycles z.2.1, ∃ D ∈ (cycles z.2.1).erase A,
    0 < turns i z.2.2.2 A ∧ turns i z.2.2.2 D < 0

def CancellationEvent : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d b K : ℝ, ∃ L₀ : ℕ, 0 < R ∧ 0 < a ∧ 0 < d ∧ 0 < b ∧ 0 < K ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ r : ℝ, 0 < r → r ≤ R →
        let B := beta s r
        InVolume s r a C d L ∧
        (∃ p : ℝ, HasSum (fun z : Sample L => if neutral z then 0 else density r B z) p ∧
          p ≤ 3*C*Real.exp (-(L:ℝ))) ∧
        ∀ i : Axis, ∃ p q : ℝ,
          HasSum (fun z : Sample L => if opposed i z then density r B z else 0) p ∧
          HasSum (fun z : Sample L => if opposed i z then density r B z * withinCycle i z else 0) q ∧
          b / (L:ℝ)^3 ≤ p ∧ a/2 * L ≤ q ∧ 0 ≤ I L r B i - q ∧
          I L r B i - q ≤ K * (L:ℝ)^4 * Real.exp (-(L:ℝ)) ∧ ∃ z : Sample L, 0 < density r B z ∧ opposed i z

scoped instance sampleMeasurable (L : ℕ) : MeasurableSpace (Sample L) := ⊤
scoped instance sampleDiscrete (L : ℕ) : MeasurableSingletonClass (Sample L) := ⟨fun _ => trivial⟩
def gibbs (L : ℕ) (r B : ℝ) : Measure (Sample L) :=
  Measure.sum fun z : Sample L => ENNReal.ofReal (density r B z) • Measure.dirac z

def IntegralLaw : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β → ∀ i : Axis,
    let r := t/U; let B := β*U; let μ := gibbs L r B
    let W := fun z : Sample L => (winding z.2.2.2 i : ℝ)
    IsProbabilityMeasure μ ∧ (∀ z : Sample L, μ.real {z} = density r B z) ∧
    (∀ σ : Wiring (L^3), μ.real {z | z.2.1 = σ} = prob L r B σ) ∧
    (∀ u : ℝ, MeasureTheory.Integrable (fun z : Sample L =>
      Real.exp (u * ∑ A ∈ cycles z.2.1, |turns i z.2.2.2 A|)) μ) ∧
    MeasureTheory.Integrable (absolutePairs i) μ ∧ MeasureTheory.Integrable (withinCycle i) μ ∧
    MeasureTheory.Integrable (betweenCycles i) μ ∧ MeasureTheory.Integrable (fun z => (W z)^2) μ ∧
    (∫ z, withinCycle i z ∂μ) = I L r B i ∧ (∫ z, betweenCycles i z ∂μ) = J L r B i ∧
    I L r B i + J L r B i = (∫ z, (W z)^2 ∂μ) ∧ (∫ z, (W z)^2 ∂μ) = β * L * helicity L U r β i ∧
    (∀ φ : ℝ, MeasureTheory.Integrable (character i φ) μ ∧
      (∫ z, character i φ z ∂μ) = traceφ L U r β i φ / (Z L r B : ℂ))

def IntegralUniform : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d b K : ℝ, ∃ L₀ : ℕ, 0 < R ∧ 0 < a ∧ 0 < d ∧ 0 < b ∧ 0 < K ∧ 3 ≤ L₀ ∧
      UniformRatio s R ∧ (∀ r, 0 < r → r ≤ R → ∀ U, 0 < U → Coexist U s r) ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ r : ℝ, 0 < r → r ≤ R →
        let B := beta s r; let μ := gibbs L r B
        IsProbabilityMeasure μ ∧ d ≤ μ.real {z | giant d z.2.1} ∧
        μ.real {z | ¬neutral z} ≤ 3*C*Real.exp (-(L:ℝ)) ∧
        ∀ i : Axis,
          let X := ∫ z, withinCycle i z ∂μ; let Y := ∫ z, betweenCycles i z ∂μ
          let A := {z : Sample L | opposed i z}; let Q := ∫ z in A, withinCycle i z ∂μ
          a * L ≤ X ∧ 0 ≤ X + Y ∧ X + Y ≤ C*Real.exp (-(L:ℝ)) ∧
          0 ≤ Y / X + 1 ∧ Y / X + 1 ≤ C*Real.exp (-(L:ℝ))/(a*L) ∧
          b / (L:ℝ)^3 ≤ μ.real A ∧ a/2 * L ≤ Q ∧ 0 ≤ X - Q ∧ X - Q ≤ K * (L:ℝ)^4 * Real.exp (-(L:ℝ))

abbrev Hop (L : ℕ) := Edge L × Particle L
abbrev Path (L : ℕ) := Wiring (L^3) × Named L × List (Hop L)
def steps (w : Word L n) : List (Hop L) := (List.ofFn w).filterMap id
def record (z : Sample L) : Path L := (z.2.1,z.2.2.1,steps z.2.2.2)
def updateLabel (x : Named L) (e : Hop L) := Function.update x e.2 (dst e.1)
def endpoint (x : Named L) (v : List (Hop L)) := v.foldl updateLabel x
def legal (x : Named L) : List (Hop L) → Prop
  | [] => True
  | e :: v => x e.2 = src e.1 ∧ legal (updateLabel x e) v
def ordered (U t : ℝ) (β : ℝ) (x : Named L) (v : List (Hop L)) : ℝ :=
  match v with
  | [] => Real.exp (-β * U * potential (occupation x))
  | e :: tail =>
    if x e.2 = src e.1 then
      ∫ u in (0:ℝ)..β, Real.exp (-(β-u) * U * potential (occupation x)) * t * ordered U t u (updateLabel x e) tail
    else 0
def pathMass (U t β : ℝ) (p : Path L) : ℝ :=
  if endpoint p.2.1 p.2.2 = p.2.1 ∘ p.1 then
    ordered U t β p.2.1 p.2.2 / (Nat.factorial (L^3) * Z L (t/U) (β*U))
  else 0
def pathLift (i : Axis) (p : Path L) (A : Finset (Particle L)) : ℤ :=
  (p.2.2.map fun e => if e.2 ∈ A then step e.1 i else 0).sum
def pathTurns (i : Axis) (p : Path L) (A : Finset (Particle L)) : ℝ := (pathLift i p A : ℝ) / L
def pathSelf (i : Axis) (p : Path L) := ∑ A ∈ cycles p.1, pathTurns i p A ^ 2
def pathCross (i : Axis) (p : Path L) :=
  ∑ A ∈ cycles p.1, ∑ D ∈ (cycles p.1).erase A, pathTurns i p A * pathTurns i p D

def OrderedTime : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β →
    let r := t/U; let B := β*U; let μ := gibbs L r B; let m := pathMass (L := L) U t β
    (∀ (x : Named L) (e : Hop L) (v : List (Hop L)),
      IntervalIntegrable (fun u => Real.exp (-(β-u) * U * potential (occupation x)) *
        t * ordered U t u (updateLabel x e) v) volume 0 β) ∧
    HasSum m 1 ∧
    (∀ p : Path L, 0 ≤ m p ∧ μ.real {z | record z = p} = m p ∧
       (0 < m p → legal p.2.1 p.2.2 ∧ endpoint p.2.1 p.2.2 = p.2.1 ∘ p.1 ∧
         ∀ i : Axis, ∀ A ∈ cycles p.1, ∃ k : ℤ, pathLift i p A = L * k)) ∧
    (∀ f : Path L → ℝ, ∀ v : ℝ, HasSum (fun z => density r B z * f (record z)) v →
      HasSum (fun p => m p * f p) v) ∧
    ∀ i : Axis, HasSum (fun p => m p * pathSelf i p) (I L r B i) ∧
      HasSum (fun p => m p * pathCross i p) (J L r B i)

scoped instance pathMeasurable (L : ℕ) : MeasurableSpace (Path L) := ⊤
scoped instance pathDiscrete (L : ℕ) : MeasurableSingletonClass (Path L) := ⟨fun _ => trivial⟩
def pathGibbs (L : ℕ) (U t β : ℝ) : Measure (Path L) := (gibbs L (t/U) (β*U)).map record
def totalTurns {L : ℕ} (i : Axis) (p : Path L) := ∑ A ∈ cycles p.1, pathTurns i p A
open Matrix NormedSpace in
def magneticFree (L : ℕ) (U t β : ℝ) (i : Axis) (φ : ℝ) :=
  -Real.log (trace (exp (-β • magnetic L U t i φ))).re / β
def pathI (L : ℕ) (U t β : ℝ) (i : Axis) := ∫ p, pathSelf i p ∂pathGibbs L U t β
def pathJ (L : ℕ) (U t β : ℝ) (i : Axis) := ∫ p, pathCross i p ∂pathGibbs L U t β

def PathLaw : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β →
    let μ := pathGibbs L U t β
    IsProbabilityMeasure μ ∧ (∀ p : Path L, μ.real {p} = pathMass U t β p) ∧
    (∀ σ : Wiring (L^3), μ.real {p | p.1 = σ} = prob L (t/U) (β*U) σ) ∧
    ∀ i : Axis,
      let X := pathI L U t β i; let Y := pathJ L U t β i; let F := magneticFree L U t β i
      X = I L (t/U) (β*U) i ∧ Y = J L (t/U) (β*U) i ∧
      MeasureTheory.Integrable (pathSelf i) μ ∧ MeasureTheory.Integrable (pathCross i) μ ∧
      MeasureTheory.Integrable (fun p => totalTurns i p ^ 2) μ ∧
      X + Y = (∫ p, totalTurns i p ^ 2 ∂μ) ∧ HasDerivAt F 0 0 ∧
      HasDerivAt (deriv F) ((X + Y) / β) 0 ∧ X + Y = β * L * helicity L U (t/U) β i

def OrderedWQ : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d : ℝ, ∃ L₀ : ℕ, 0 < R ∧ 0 < a ∧ 0 < d ∧ 3 ≤ L₀ ∧
      (∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
        let μ := pathGibbs L U t β
        IsProbabilityMeasure μ ∧ d ≤ μ.real {p | giant d p.1} ∧ ∀ i : Axis,
          let X := pathI L U t β i; let Y := pathJ L U t β i
          a ≤ X/L ∧ (X+Y)/L = β * helicity L U (t/U) β i ∧ 0 < X+Y ∧
          X+Y ≤ C*Real.exp (-(L:ℝ)) ∧ (X+Y)/L ≤ C*s*Real.exp (-(L:ℝ)) ∧ Y/L ≤ -(a/2) ∧
          0 < Y/X+1 ∧ Y/X+1 ≤ C*Real.exp (-(L:ℝ))/(a*L)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
        ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
          ∀ i : Axis, |pathJ L U t β i / pathI L U t β i + 1| < ε) ∧
      ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
        β = inverseTemperature U s (t/U) ∧ Coexist U s (t/U)

abbrev Times (p : Path L) := Fin p.2.2.length → ℝ
abbrev Timed (L : ℕ) := Σ p : Path L, Times p
def clocks (U t β : ℝ) (x : Named L) (v : List (Hop L)) : (Fin v.length → ℝ) → ℝ :=
  match v with
  | [] => fun _ => Real.exp (-β * U * potential (occupation x))
  | e :: w => fun u =>
    if x e.2 = src e.1 ∧ 0 < u 0 ∧ u 0 < β then
      Real.exp (-(β-u 0)*U*potential (occupation x)) * t * clocks U t (u 0) (updateLabel x e) w (fun j => u j.succ)
    else 0
def stampDensity (U t β : ℝ) (z : Timed L) : ℝ :=
  if endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 then
    (Nat.factorial (L^3) * Z L (t/U) (β*U))⁻¹ * clocks U t β z.1.2.1 z.1.2.2 z.2
  else 0
def timedBase (L : ℕ) : Measure (Timed L) :=
  Measure.sum fun p : Path L => (volume : Measure (Times p)).map (Sigma.mk p)
def timedGibbs (L : ℕ) (U t β : ℝ) : Measure (Timed L) :=
  (timedBase L).withDensity fun z => ENNReal.ofReal (stampDensity U t β z)
def timedI (L : ℕ) (U t β : ℝ) (i : Axis) := ∫ z, pathSelf i z.1 ∂timedGibbs L U t β
def timedJ (L : ℕ) (U t β : ℝ) (i : Axis) := ∫ z, pathCross i z.1 ∂timedGibbs L U t β
def admissible (β : ℝ) (z : Timed L) : Prop :=
  StrictAnti z.2 ∧ (∀ j, z.2 j ∈ Set.Ioo (0:ℝ) β) ∧
  legal z.1.2.1 z.1.2.2 ∧ endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 ∧
  ∀ i : Axis, (∀ A ∈ cycles z.1.1, ∃ k : ℤ, pathLift i z.1 A = L * k) ∧
    ∃ k : ℤ, (z.1.2.2.map fun e => step e.1 i).sum = L * k ∧ totalTurns i z.1 = k
def pathAbs (i : Axis) (p : Path L) :=
  ∑ A ∈ cycles p.1, ∑ D ∈ (cycles p.1).erase A, |pathTurns i p A * pathTurns i p D|
def pathExp (i : Axis) (a : ℝ) (p : Path L) := Real.exp (a * ∑ A ∈ cycles p.1, |pathTurns i p A|)
def pathCharacter (i : Axis) (φ : ℝ) (p : Path L) : ℂ :=
  ∏ A ∈ cycles p.1, Complex.exp ((↑(φ * pathTurns i p A : ℝ) : ℂ) * Complex.I)

open Matrix NormedSpace in
def TimedLaw : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β →
    let μ := timedGibbs L U t β; let f := stampDensity (L := L) U t β
    Measurable f ∧ (∀ z, 0 ≤ f z) ∧ MeasureTheory.Integrable f (timedBase L) ∧
    (∫ z, f z ∂timedBase L) = 1 ∧ (∀ p : Path L, (∫ u : Times p, f ⟨p,u⟩) = pathMass U t β p) ∧
    IsProbabilityMeasure μ ∧ μ.map Sigma.fst = pathGibbs L U t β ∧ (∃ z, 0 < f z) ∧
    (∀ z, 0 < f z ↔ admissible β z ∧ (0 < t ∨ z.1.2.2 = [])) ∧ (∀ᵐ z ∂μ, admissible β z) ∧
    ∀ i : Axis,
      let X := timedI L U t β i; let Y := timedJ L U t β i; let F := magneticFree L U t β i
      X = I L (t/U) (β*U) i ∧ Y = J L (t/U) (β*U) i ∧
      MeasureTheory.Integrable (fun z => pathSelf i z.1) μ ∧
      MeasureTheory.Integrable (fun z => pathCross i z.1) μ ∧
      MeasureTheory.Integrable (fun z => totalTurns i z.1 ^ 2) μ ∧
      X + Y = (∫ z, totalTurns i z.1 ^ 2 ∂μ) ∧ HasDerivAt F 0 0 ∧
      HasDerivAt (deriv F) ((X + Y) / β) 0 ∧ X + Y = β * L * helicity L U (t/U) β i ∧
      MeasureTheory.Integrable (fun z => pathAbs i z.1) μ ∧
      (∀ a, MeasureTheory.Integrable (fun z => pathExp i a z.1) μ) ∧
      ∀ φ, MeasureTheory.Integrable (fun z => pathCharacter i φ z.1) μ ∧
        (∫ z, pathCharacter i φ z.1 ∂μ) = trace (exp (-β • magnetic L U t i φ)) / (Z L (t/U) (β*U) : ℂ)

def TimedWQ : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d : ℝ, ∃ L₀ : ℕ, 0 < R ∧ 0 < a ∧ 0 < d ∧ 3 ≤ L₀ ∧
      (∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ d ≤ μ.real {z | giant d z.1.1} ∧ ∀ i : Axis,
          let X := timedI L U t β i; let Y := timedJ L U t β i
          a ≤ X/L ∧ (X+Y)/L = β * helicity L U (t/U) β i ∧ 0 < X+Y ∧
          X+Y ≤ C*Real.exp (-(L:ℝ)) ∧ (X+Y)/L ≤ C*s*Real.exp (-(L:ℝ)) ∧ Y/L ≤ -(a/2) ∧
          0 < Y/X+1 ∧ Y/X+1 ≤ C*Real.exp (-(L:ℝ))/(a*L)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
        ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
          ∀ i : Axis, |timedJ L U t β i / timedI L U t β i + 1| < ε) ∧
      ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
        β = inverseTemperature U s (t/U) ∧ Coexist U s (t/U)

def pathNeutral (p : Path L) := ∀ j : Axis, totalTurns j p = 0
def pathOpposed (i : Axis) (p : Path L) :=
  pathNeutral p ∧ ∃ A ∈ cycles p.1, ∃ B ∈ (cycles p.1).erase A,
    0 < pathTurns i p A ∧ pathTurns i p B < 0

def TimedCancellation : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d b K : ℝ, ∃ L₀ : ℕ, 0 < R ∧ 0 < a ∧ 0 < d ∧ 0 < b ∧ 0 < K ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧ d ≤ P₂ L (t/U) (β*U) ∧
        d ≤ μ.real {z | giant d z.1.1} ∧ μ.real {z | ¬pathNeutral z.1} ≤ 3*C*Real.exp (-(L:ℝ)) ∧
        ∀ i : Axis,
          let X := timedI L U t β i; let Y := timedJ L U t β i
          let A := {z : Timed L | pathOpposed i z.1}
          let Q := ∫ z in A, pathSelf i z.1 ∂μ; let D := ∫ z in A, pathCross i z.1 ∂μ
          a * L ≤ X ∧ 0 < X + Y ∧ X + Y ≤ C*Real.exp (-(L:ℝ)) ∧ Y/L ≤ -(a/2) ∧
          0 < Y/X+1 ∧ Y/X+1 ≤ C*Real.exp (-(L:ℝ))/(a*L) ∧ MeasurableSet A ∧ b/(L:ℝ)^3 ≤ μ.real A ∧
          a/2*L ≤ Q ∧ D = -Q ∧ 0 ≤ X-Q ∧ X-Q ≤ K*(L:ℝ)^4*Real.exp (-(L:ℝ)) ∧
          |Y-D| ≤ (K+C)*(L:ℝ)^4*Real.exp (-(L:ℝ))

def OnGiant (L : ℕ) (μ : Measure (Timed L)) (i : Axis) (a d b C K : ℝ) : Prop :=
  let G := {z : Timed L | giant d z.1.1}; let A := G ∩ {z : Timed L | pathOpposed i z.1}
  let X := ∫ z in G, pathSelf i z.1 ∂μ; let Y := ∫ z in G, pathCross i z.1 ∂μ
  let Q := ∫ z in A, pathSelf i z.1 ∂μ; let D := ∫ z in A, pathCross i z.1 ∂μ
  a*L ≤ X ∧ X+Y = (∫ z in G, totalTurns i z.1 ^ 2 ∂μ) ∧ 0 ≤ X+Y ∧ X+Y ≤ C*Real.exp (-(L:ℝ)) ∧
  Y/L ≤ -(a/2) ∧ 0 ≤ Y/X+1 ∧ Y/X+1 ≤ C*Real.exp (-(L:ℝ))/(a*L) ∧ MeasurableSet A ∧
  b/(L:ℝ)^3 ≤ μ.real A ∧ a/2*L ≤ Q ∧ D = -Q ∧ 0 ≤ X-Q ∧
  X-Q ≤ K*(L:ℝ)^4*Real.exp (-(L:ℝ)) ∧ |Y-D| ≤ (K+C)*(L:ℝ)^4*Real.exp (-(L:ℝ))

def GiantCancellation : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∃ R a d b K : ℝ, ∃ L₀ : ℕ, 0 < R ∧ 0 < a ∧ 0 < d ∧ 0 < b ∧ 0 < K ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
        let μ := timedGibbs L U t β
        IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧ d ≤ P₂ L (t/U) (β*U) ∧
        d ≤ μ.real {z | giant d z.1.1} ∧ ∀ i : Axis, OnGiant L μ i a d b C K

def PhysicalLimits : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R a C d : ℝ, 0 < R ∧ 0 < a ∧ 0 < C ∧ 0 < d ∧
    ∀ U t : ℝ, 0 < U → 0 < t → t/U ≤ R →
      let r := t/U; let β := s*U/(2*t^2); let B := β*U
      0 < β ∧ 2*β*t^2/U = s ∧ Coexist U s r ∧
      (∀ᶠ L : ℕ in atTop, d ≤ giantMass L r B d ∧ ∀ i : Axis,
        a ≤ I L r B i / L ∧ J L r B i / L ≤ -(a/2) ∧
        (I L r B i + J L r B i) / L = β*helicity L U r β i ∧
        0 ≤ β*helicity L U r β i ∧ β*helicity L U r β i ≤ C*Real.exp (-(L:ℝ)) / L) ∧
      ∀ i : Axis,
        0 < liminf (fun L : ℕ => (↑(I L r B i / L) : EReal)) atTop ∧
        limsup (fun L : ℕ => (↑(J L r B i / L) : EReal)) atTop < 0 ∧
        Tendsto (fun L : ℕ => I L r B i + J L r B i) atTop (𝓝 0) ∧
        Tendsto (fun L : ℕ => J L r B i / I L r B i) atTop (𝓝 (-1))

def Prescribed {L : ℕ} (x : Named L) (σ : Wiring (L^3))
    (k : Finset (Particle L) → Axis → ℤ) (z : Sample L) : Prop :=
  z.2.2.1 = x ∧ z.2.1 = σ ∧ ∀ A ∈ cycles σ, ∀ i : Axis,
    turn z.2.2.2 i A = k A i ∧ lift z.2.2.2 i A = L * k A i

def FullSupport : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
    let r := t/U; let B := β*U; let μ := gibbs L r B
    (∀ x : Named L, ∀ σ : Wiring (L^3), ∀ k : Finset (Particle L) → Axis → ℤ,
      0 < μ.real {z | Prescribed x σ k z} ∧
        ∃ v, 0 < pathMass U t β (σ,x,v) ∧ ∀ A ∈ cycles σ, ∀ i : Axis, pathLift i (σ,x,v) A = L * k A i) ∧
    (∀ i : Axis, 0 < I L r B i ∧ 0 < I L r B i + J L r B i ∧ 0 < helicity L U r β i) ∧
    (2 ≤ L → ∀ x : Named L,
      0 < μ.real {z | z.2.2.1 = x ∧ z.2.1 = 1 ∧ ∀ i : Axis, opposed i z} ∧
      0 < μ.real {z | z.2.2.1 = x ∧ z.2.1 = 1 ∧ neutral z ∧ ∀ i : Axis, withinCycle i z = 0})

/-- Sum of squared windings restricted to cycles containing at least fraction δ of all particles. -/
def macroSelf (δ : ℝ) (i : Axis) (p : Path L) : ℝ :=
  ∑ A ∈ (cycles p.1).filter (fun A => δ * (L:ℝ)^3 ≤ A.card), pathTurns i p A ^ 2

def macroEvent (L : ℕ) (δ b : ℝ) (i : Axis) : Set (Timed L) :=
  {z | ∃ A ∈ cycles z.1.1, δ * (L:ℝ)^3 ≤ A.card ∧ b * Real.sqrt L ≤ |pathTurns i z.1 A|}

def MacroMoment : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R δ a : ℝ, ∃ L₀ : ℕ, 0 < R ∧ 0 < δ ∧ 0 < a ∧ 3 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
      let μ := timedGibbs L U t β
      IsProbabilityMeasure μ ∧ ∀ i : Axis,
        MeasureTheory.Integrable (fun z : Timed L => macroSelf δ i z.1) μ ∧
        a * L ≤ ∫ z, macroSelf δ i z.1 ∂μ

def MacroWinding : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p : ℝ, ∃ L₀ : ℕ,
    0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 3 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
      let μ := timedGibbs L U t β
      IsProbabilityMeasure μ ∧ ∀ i : Axis,
        MeasurableSet (macroEvent L δ b i) ∧ p ≤ μ.real (macroEvent L δ b i)

def macroCross (δ : ℝ) (i : Axis) (p : Path L) : ℝ :=
  ∑ A ∈ (cycles p.1).filter (fun A => δ * (L:ℝ)^3 ≤ A.card),
    ∑ B ∈ (cycles p.1).erase A, pathTurns i p A * pathTurns i p B

def macroOpposed (L : ℕ) (δ b : ℝ) (i : Axis) := macroEvent L δ b i ∩ {z | pathOpposed i z.1}

def MacroPair : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p a : ℝ, ∃ L₀ : ℕ,
    0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 0 < a ∧ 3 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
      let μ := timedGibbs L U t β
      IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧ ∀ i : Axis,
        let A := macroOpposed L δ b i; let Q := ∫ z in A, macroSelf δ i z.1 ∂μ
        MeasurableSet A ∧ p / (L:ℝ)^3 ≤ μ.real A ∧ a * L ≤ Q ∧
        MeasureTheory.IntegrableOn (fun z => macroCross δ i z.1) A μ ∧
        (∫ z in A, macroCross δ i z.1 ∂μ) = -Q

/-- Per-cycle absolute cancellation residual summed over all cycles before taking expectations. -/
def pathResidual (i : Axis) (x : Path L) : ℝ :=
  ∑ A ∈ cycles x.1, |pathTurns i x A ^ 2 +
    ∑ B ∈ (cycles x.1).erase A, pathTurns i x A * pathTurns i x B|

def hasCompensation (i : Axis) (x : Path L) (A : Finset (Particle L)) :=
  (∑ B ∈ (cycles x.1).erase A, pathTurns i x B) = -pathTurns i x A ∧
  ∃ B ∈ (cycles x.1).erase A, pathTurns i x A * pathTurns i x B < 0

def MacroCancellation : Prop :=
  ∃ s₀ : ℝ, 2048 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p a : ℝ, ∃ L₀ : ℕ,
    0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 0 < a ∧ 3 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
      let μ := timedGibbs L U t β
      IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧ ∀ i : Axis,
        let E := macroOpposed L δ b i; let Q := ∫ z in E, macroSelf δ i z.1 ∂μ
        let X := ∫ z, macroSelf δ i z.1 ∂μ; let Y := ∫ z, macroCross δ i z.1 ∂μ
        MeasurableSet E ∧ p ≤ μ.real E ∧
        (∀ z ∈ E, pathNeutral z.1 ∧ ∃ A ∈ cycles z.1.1, δ * (L:ℝ)^3 ≤ A.card ∧
          b * Real.sqrt L ≤ |pathTurns i z.1 A| ∧ hasCompensation i z.1 A) ∧
        MeasureTheory.Integrable (fun z => macroSelf δ i z.1) μ ∧
        MeasureTheory.Integrable (fun z => macroCross δ i z.1) μ ∧
        MeasureTheory.Integrable (fun z => pathResidual i z.1) μ ∧
        a * L ≤ Q ∧ Q ≤ X ∧ (∫ z in E, macroCross δ i z.1 ∂μ) = -Q ∧
        (∫ z, pathResidual i z.1 ∂μ) ≤ Real.exp (-(L:ℝ)/2) ∧
        |X+Y| ≤ Real.exp (-(L:ℝ)/2) ∧ Y/L ≤ -(a/2) ∧ |Y/X+1| ≤ Real.exp (-(L:ℝ)/2)/(a*L)

/-- Neutral histories in which all labels in P lie in a single macroscopic cycle winding with sign u. -/
def tagged (δ b : ℝ) (i : Axis) (P : Finset (Particle L)) (u : ℝ) (q : Path L) : Prop :=
  pathNeutral q ∧ ∃ A ∈ cycles q.1, P ⊆ A ∧ δ * (L:ℝ)^3 ≤ A.card ∧
    b * Real.sqrt L ≤ u * pathTurns i q A

def taggedEvent (δ b : ℝ) (i : Axis) (P : Finset (Particle L)) (u : ℝ) : Set (Timed L) :=
  {z | tagged δ b i P u z.1}

def TaggedWinding : Prop :=
  ∃ s₀ : ℝ, 2048 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p : ℝ, ∃ L₀ : ℕ,
    0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 3 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
      let μ := timedGibbs L U t β
      IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧ 1 ≤ δ * (L:ℝ)^3 / 2 ∧
      ∀ (i : Axis) (P : Finset (Particle L)),
        let F := taggedEvent δ b i P
        MeasurableSet (F 1) ∧ MeasurableSet (F (-1)) ∧ μ.real (F 1) = μ.real (F (-1)) ∧
        (P.Nonempty → Disjoint (F 1) (F (-1))) ∧
        ((P.card : ℝ) ≤ δ * (L:ℝ)^3 / 2 → p * (δ/2)^P.card ≤ μ.real (F 1))

def FixedTags : Prop :=
  ∃ s₀ : ℝ, 2048 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R δ b : ℝ, 0 < R ∧ 0 < δ ∧ 0 < b ∧
    ∀ k : ℕ, 0 < k → ∃ p : ℝ, ∃ L₀ : ℕ, 0 < p ∧ 3 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → (∃ P : Finset (Particle L), P.card = k) ∧
        ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
          let μ := timedGibbs L U t β
          IsProbabilityMeasure μ ∧ Coexist U s (t/U) ∧
          ∀ (i : Axis) (P : Finset (Particle L)), P.card = k →
            let F := taggedEvent δ b i P
            Disjoint (F 1) (F (-1)) ∧ p ≤ μ.real (F 1) ∧ p ≤ μ.real (F (-1)) ∧
            μ.real (F 1) = μ.real (F (-1)) ∧ μ.real (F 1 ∪ F (-1)) = 2 * μ.real (F 1)

def JointAxis (L : ℕ) (U t β C δ b p : ℝ) (i : Axis) : Prop :=
  let μ := timedGibbs L U t β; let I := timedI L U t β i; let J := timedJ L U t β i
  let F := magneticFree L U t β i; let E := macroOpposed L δ b i
  let Q := ∫ z in E, macroSelf δ i z.1 ∂μ; let X := ∫ z, macroSelf δ i z.1 ∂μ
  let Y := ∫ z, macroCross δ i z.1 ∂μ; let a := p*b^2
  MeasurableSet E ∧ p ≤ μ.real E ∧
  (∀ z ∈ E, pathNeutral z.1 ∧ ∃ A ∈ cycles z.1.1, δ * (L:ℝ)^3 ≤ A.card ∧
    b * Real.sqrt L ≤ |pathTurns i z.1 A| ∧ hasCompensation i z.1 A) ∧
  (∀ P : Finset (Particle L), (P.card:ℝ) ≤ δ * (L:ℝ)^3 / 2 →
    let T := taggedEvent δ b i P
    p/2 * (δ/2)^P.card ≤ μ.real (T 1) ∧ μ.real (T 1) = μ.real (T (-1))) ∧
  a*L ≤ Q ∧ Q ≤ X ∧ X ≤ I ∧ a ≤ I/L ∧ (∫ z in E, macroCross δ i z.1 ∂μ) = -Q ∧
  |X+Y| ≤ (∫ z, pathResidual i z.1 ∂μ) ∧ (∫ z, pathResidual i z.1 ∂μ) ≤ Real.exp (-(L:ℝ)/2) ∧
  Y/L ≤ -(a/2) ∧ |Y/X+1| ≤ Real.exp (-(L:ℝ)/2)/(a*L) ∧
  I+J = (∫ z, totalTurns i z.1 ^ 2 ∂μ) ∧ HasDerivAt F 0 0 ∧
  HasDerivAt (deriv F) ((I+J)/β) 0 ∧ I+J = β*L*helicity L U (t/U) β i ∧
  0 < I+J ∧ I+J ≤ C*Real.exp (-(L:ℝ)) ∧ J/L ≤ -(a/2) ∧ 0 < J/I+1 ∧
  J/I+1 ≤ C*Real.exp (-(L:ℝ))/(a*L)

def JointWinding : Prop :=
  ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p : ℝ, ∃ L₀ : ℕ,
    0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 3 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2*β*t^2/U = s → t/U ≤ R →
      let μ := timedGibbs L U t β
      IsProbabilityMeasure μ ∧ β = inverseTemperature U s (t/U) ∧ Coexist U s (t/U) ∧
      1 ≤ δ * (L:ℝ)^3 / 2 ∧ μ.real {z | ¬pathNeutral z.1} ≤ 3*C*Real.exp (-(L:ℝ)) ∧
      ∀ i : Axis, JointAxis L U t β C δ b p i

end Spec

/-- Constructs `timedGibbs` and proves normalization, positive-density support, integrability, character identity, and twist curvature. -/
theorem timed_law : TimedLaw := by sorry

/-- Proves uniform per-cycle winding, exponential cancellation, macroscopic-cycle probability, and coexistence on continuous-time histories. -/
theorem timed_wq : TimedWQ := by sorry

/-- Isolates the exact neutral opposite-winding event on continuous-time histories with probability, moment, and remainder bounds. -/
theorem timed_cancellation : TimedCancellation := by sorry

/-- Restricts both winding moments on continuous-time histories to the macroscopic-cycle event while retaining exact neutral opposition. -/
theorem giant_cancellation : GiantCancellation := by sorry

/-- Constructs the pure hop-list Gibbs measure `pathGibbs` and proves normalization, marginals, integrability, and free-energy curvature. -/
theorem path_law : PathLaw := by sorry

/-- Proves uniform per-cycle winding, strict finite-volume positivity, exponential cancellation, and coexistence on pure hop-list histories. -/
theorem ordered_wq : OrderedWQ := by sorry

/-- Identifies the physical untwisted and Peierls-twisted Hamiltonians with their rescaled counterparts and proves the cycle-character trace formula. -/
theorem model : Identification := by sorry

/-- Establishes the finite-volume discrete-history identities for all positive system sizes and nonnegative hopping, including twist curvature. -/
theorem finite : Finite := by sorry

/-- Proves the uniform dimensionless winding-cancellation predicate with universal constants C, c, and s₀ chosen before s. -/
theorem wq : WQ := by sorry

/-- Proves the quantitative uniform theorem with a single r-independent volume threshold L₀(s) bounding P₂, giantMass, and cancellation ratios. -/
theorem uniform : Uniform := by sorry

/-- Deduces the fixed-parameter dimensionless winding-cancellation theorem as a corollary of the uniform bound. -/
theorem w3 : W3 := by sorry

/-- States fixed-parameter winding cancellation and macroscopic-cycle coexistence directly in physical couplings U, t, and β = s U / (2 t²). -/
theorem fixed_parameters : Physical := by sorry

/-- Proves the discrete-sum formulation of exact neutral counterflow with probability, self-moment, remainder bounds, and explicit witnesses. -/
theorem exact_event : CancellationEvent := by sorry

/-- Formulates the finite-volume discrete-history expectations, twist curvature, exponential moments, and character identity as Bochner integrals. -/
theorem integrals : IntegralLaw := by sorry

/-- Combines uniform ratio convergence, coexistence, macroscopic-cycle probability, non-neutral tail, and neutral-opposition set integrals on `gibbs`. -/
theorem uniform_integrals : IntegralUniform := by sorry

/-- Proves interval integrability of the physical Duhamel recursion and shows that erasing waiting letters preserves probabilities and winding means. -/
theorem ordered_time : OrderedTime := by sorry

/-- Establishes extended-real lower and upper thermodynamic limits of I_L / L and J_L / L together with I_L + J_L → 0 and J_L / I_L → -1. -/
theorem physical_limits : PhysicalLimits := by sorry

/-- Proves that at positive hopping every prescribed configuration, permutation, and integer winding 3-vector assignment carries positive probability. -/
theorem full_support : FullSupport := by sorry

/-- Proves a uniform linear lower bound on the squared winding sum restricted solely to macroscopic cycles of size at least δ L³. -/
theorem macro_moment : MacroMoment := by sorry

/-- Establishes simultaneous macroscopic size, order-√L winding on the same cycle, and exact neutrality with inverse-volume probability and exact cancellation. -/
theorem macro_pair : MacroPair := by sorry

/-- Proves a volume-independent positive probability that a single macroscopic cycle of size at least δ L³ winds by at least b √L. -/
theorem macro_winding : MacroWinding := by sorry

/-- Combines volume-independent positive probability of a winding macroscopic cycle with exact all-axis neutrality and exponentially small per-cycle residuals. -/
theorem macro_cancellation : MacroCancellation := by sorry

/-- Proves that any prescribed particle subset of size at most δ L³ / 2 belongs to a single neutral winding macroscopic cycle with equal signed probabilities. -/
theorem tagged_winding : TaggedWinding := by sorry

/-- Fixes any positive number k of distinct particle labels and establishes volume-uniform equal positive probabilities for both winding signs. -/
theorem fixed_tags : FixedTags := by sorry

/-- Combines physical curvature, both cancellation ratios, macroscopic same-cycle winding probability, and prescribed-label bounds under shared thresholds. -/
theorem joint_winding : JointWinding := by sorry

end MottWinding
