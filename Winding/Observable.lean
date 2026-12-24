module

public import Mott.Curvature
public import Mott.Counting
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Observables of one and the same labelled canonical history -/

@[expose] public section
noncomputable section
open Classical Finset Equiv

namespace Mott.Wind

abbrev Particle (L : ℕ) := Fin (L ^ 3)
abbrev Sample (L : ℕ) := Σ n, History L n

variable {L n N : ℕ}

/-- The image eliminates duplicates, including for cycles of length one. -/
def cycles (σ : Wiring N) := univ.image (orbit σ)

/-- Contribution of a single event to one real label. -/
def part (u : Event L → ℤ) (j : Particle L) (e : Event L) : ℤ :=
  e.elim 0 fun p => if j = p.2 then u e else 0

def signedHops (w : Word L n) (i : Axis) (j : Particle L) : ℤ :=
  ∑ k, part (fun e => increment e i) j (w k)

def seamHops (w : Word L n) (i : Axis) (j : Particle L) : ℤ :=
  ∑ k, part (fun e => crossing e i) j (w k)

/-- Net number of signed microscopic hops of all labels in C. -/
def lift (w : Word L n) (i : Axis) (C : Finset (Particle L)) : ℤ :=
  ∑ j ∈ C, signedHops w i j

/-- Integer representative. On the support and on whole cycles,
`lift w i C = L * turn w i C`. -/
def turn (w : Word L n) (i : Axis) (C : Finset (Particle L)) : ℤ :=
  ∑ j ∈ C, seamHops w i j

def selfTerm (i : Axis) (h : History L n) : ℝ :=
  ∑ C ∈ cycles h.1, (turn h.2.2 i C : ℝ) ^ 2

/-- Distinct, ordered pairs. -/
def crossTerm (i : Axis) (h : History L n) : ℝ :=
  ∑ C ∈ cycles h.1, ∑ D ∈ (cycles h.1).erase C,
    (turn h.2.2 i C : ℝ) * turn h.2.2 i D

def density (r B : ℝ) (z : Sample L) : ℝ := mass r B z.2

/-- Absolute summability on the whole countable sample space. -/
def Integrable (r B : ℝ) (f : ∀ {n}, History L n → ℝ) :=
  Summable fun z : Sample L => density r B z * f z.2

def block (r B : ℝ) (f : ∀ {n}, History L n → ℝ) (n : ℕ) : ℝ :=
  ∑ h : History L n, mass r B h * f h

def I (L : ℕ) (r B : ℝ) (i : Axis) : ℝ := ∑' n, block (L := L) r B (selfTerm i) n
def J (L : ℕ) (r B : ℝ) (i : Axis) : ℝ := ∑' n, block (L := L) r B (crossTerm i) n

end Mott.Wind
