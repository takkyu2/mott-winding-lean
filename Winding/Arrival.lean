module

public import Winding.ExponentialSeries
public import Winding.LetterBound

/-! # Differential equation before integrating the first actual waiting interval -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {r B β U t a d s C K b q : ℝ}

def generating (U t : ℝ) (x : Named L) (v : List (Hop L)) := series (coeff U t x v)

def incoming (U t : ℝ) (x : Named L) (v : List (Hop L)) (u : ℝ) : ℝ :=
  match v with
  | [] => 0
  | e :: l => factor t x e * generating U t (updateLabel x e) l u

theorem generating_sum (hu : 0 < U) (ht : 0 ≤ t) (x : Named L) (v : List (Hop L)) (u : ℝ) :
    HasSum (fun n => term (coeff U t x v) n u) (generating U t x v u) :=
  series_sum (coeff_bound hu ht x v) u

theorem generating_deriv (hu : 0 < U) (ht : 0 ≤ t) (x : Named L) (v : List (Hop L)) (u : ℝ) :
    HasDerivAt (generating U t x v)
      (stay U x * generating U t x v u + incoming U t x v u) u := by
  have hd := series_deriv (coeff_bound hu ht x v) u
  have hm := (generating_sum hu ht x v u).mul_left (stay U x)
  have he : HasSum (fun n => term (fun j => coeff U t x v (j+1)) n u)
      (stay U x * generating U t x v u + incoming U t x v u) := by
    cases v with
    | nil =>
      rw [incoming,add_zero]
      have hh : (fun n => term (fun j => coeff U t x [] (j+1)) n u) =
          fun n => stay U x * term (coeff U t x []) n u := by
        funext n; rw [term,term,coeff_empty]; ring
      rw [hh]; exact hm
    | cons e l =>
      have hh : (fun n => term (fun j => coeff U t x (e::l) (j+1)) n u) =
          fun n => stay U x * term (coeff U t x (e::l)) n u +
            factor t x e * term (coeff U t (updateLabel x e) l) n u := by
        funext n; rw [term,term,term,coeff_step hu]; ring
      rw [hh]
      exact hm.add ((generating_sum hu ht _ _ u).mul_left (factor t x e))
  rwa [series,he.tsum_eq] at hd

theorem generating_continuous (hu : 0 < U) (ht : 0 ≤ t) (x : Named L) (v : List (Hop L)) :
    Continuous (generating U t x v) :=
  continuous_iff_continuousAt.mpr fun u => (generating_deriv hu ht x v u).continuousAt

theorem incoming_continuous (hu : 0 < U) (ht : 0 ≤ t) (x : Named L) (v : List (Hop L)) :
    Continuous (incoming U t x v) := by
  cases v with
  | nil => exact continuous_const
  | cons e l => exact continuous_const.mul (generating_continuous hu ht _ _)

end Mott.Wind.Time
