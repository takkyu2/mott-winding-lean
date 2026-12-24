module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Classical Finset Equiv

namespace Mott

abbrev Wiring (N : ℕ) := Perm (Fin N)

variable {N : ℕ}

/-- The orbit of one real label, including fixed points. -/
def orbit (σ : Wiring N) (i : Fin N) : Finset (Fin N) :=
  univ.filter (σ.SameCycle i)

/-- Mean length seen by a uniform tag, for one permutation. -/
def tag (σ : Wiring N) : ℝ :=
  (∑ i, ((orbit σ i).card : ℝ)) / N

/-- Same-cycle probability with ordered sampling without replacement. -/
def pair (σ : Wiring N) : ℝ :=
  (∑ i, (((orbit σ i).erase i).card : ℝ)) / (N * ((N : ℝ) - 1))

def largest (σ : Wiring N) : ℝ :=
  (↑(univ.sup fun i => (orbit σ i).card) : ℝ) / N

def average (p : Wiring N → ℝ) (f : Wiring N → ℝ) : ℝ := ∑ σ, p σ * f σ

end Mott
