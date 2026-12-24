module

public import Winding.MeasureStatement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Pure hop histories with the physical ordered time integrals

The clock u in the recursion is the remaining physical time.
There are no diagonal letters in a path. -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory
namespace Mott.Wind.Spec

abbrev Hop (L : ℕ) := Edge L × Particle L
abbrev Path (L : ℕ) := Wiring (L^3) × Named L × List (Hop L)

variable {L n : ℕ}

def steps (w : Word L n) : List (Hop L) := (List.ofFn w).filterMap id

def record (z : Sample L) : Path L := (z.2.1,z.2.2.1,steps z.2.2.2)

def updateLabel (x : Named L) (e : Hop L) := Function.update x e.2 (dst e.1)

def endpoint (x : Named L) (v : List (Hop L)) := v.foldl updateLabel x

def legal (x : Named L) : List (Hop L) → Prop
  | [] => True
  | e :: v => x e.2 = src e.1 ∧ legal (updateLabel x e) v

/-- Duhamel expansion in physical time. The first waiting time is β-u. -/
def ordered (U t : ℝ) (β : ℝ) (x : Named L) (v : List (Hop L)) : ℝ :=
  match v with
  | [] => Real.exp (-β * U * potential (occupation x))
  | e :: tail =>
    if x e.2 = src e.1 then
      ∫ u in (0:ℝ)..β, Real.exp (-(β-u) * U * potential (occupation x)) *
        t * ordered U t u (updateLabel x e) tail
    else 0

def pathMass (U t β : ℝ) (p : Path L) : ℝ :=
  if endpoint p.2.1 p.2.2 = p.2.1 ∘ p.1 then
    ordered U t β p.2.1 p.2.2 / (Nat.factorial (L^3) * Z L (t/U) (β*U))
  else 0

def pathLift (i : Axis) (p : Path L) (A : Finset (Particle L)) : ℤ :=
  (p.2.2.map fun e => if e.2 ∈ A then step e.1 i else 0).sum

def pathTurns (i : Axis) (p : Path L) (A : Finset (Particle L)) : ℝ :=
  (pathLift i p A : ℝ) / L

def pathSelf (i : Axis) (p : Path L) :=
  ∑ A ∈ cycles p.1, pathTurns i p A ^ 2

def pathCross (i : Axis) (p : Path L) :=
  ∑ A ∈ cycles p.1, ∑ D ∈ (cycles p.1).erase A, pathTurns i p A * pathTurns i p D

def OrderedTime : Prop :=
  ∀ L : ℕ, 0 < L → ∀ U t β : ℝ, 0 < U → 0 ≤ t → 0 < β →
    let r := t/U
    let B := β*U
    let μ := gibbs L r B
    let m := pathMass (L := L) U t β
    (∀ (x : Named L) (e : Hop L) (v : List (Hop L)),
      IntervalIntegrable (fun u => Real.exp (-(β-u) * U * potential (occupation x)) *
        t * ordered U t u (updateLabel x e) v) volume 0 β) ∧
    HasSum m 1 ∧
    (∀ p : Path L, 0 ≤ m p ∧ μ.real {z | record z = p} = m p ∧
       (0 < m p → legal p.2.1 p.2.2 ∧ endpoint p.2.1 p.2.2 = p.2.1 ∘ p.1 ∧
         ∀ i : Axis, ∀ A ∈ cycles p.1, ∃ k : ℤ, pathLift i p A = L * k)) ∧
    (∀ f : Path L → ℝ, ∀ v : ℝ,
      HasSum (fun z => density r B z * f (record z)) v →
      HasSum (fun p => m p * f p) v) ∧
    ∀ i : Axis, HasSum (fun p => m p * pathSelf i p) (I L r B i) ∧
      HasSum (fun p => m p * pathCross i p) (J L r B i)

end Mott.Wind.Spec
