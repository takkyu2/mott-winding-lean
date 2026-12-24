module

public import Winding.Arrival
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration of the first holding time and the Duhamel recursion -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {r B β U t a d s C K b q : ℝ}
open MeasureTheory

def factorAt (U β : ℝ) (x : Named L) (u : ℝ) :=
  Real.exp (-β * U * potential (occupation x) - u * stay U x)

theorem factor_formula (U β : ℝ) (x : Named L) (u : ℝ) :
    factorAt U β x u = Real.exp (-(β-u) * U * potential (occupation x)) *
      Real.exp (-(offset L (u*U))) := by
  rw [factorAt,← Real.exp_add,stay]
  unfold offset
  congr 1; ring

theorem factor_deriv (U β : ℝ) (x : Named L) (u : ℝ) :
    HasDerivAt (factorAt U β x) (factorAt U β x u * (-stay U x)) u := by
  have h := (((hasDerivAt_id' u).mul_const (stay U x)).const_sub
    (-β*U*potential (occupation x))).exp
  rw [one_mul] at h
  exact h

theorem arrival_deriv (hu : 0 < U) (ht : 0 ≤ t) (β : ℝ) (x : Named L)
    (v : List (Hop L)) (u : ℝ) :
    HasDerivAt (fun z => factorAt U β x z * generating U t x v z)
      (factorAt U β x u * incoming U t x v u) u := by
  have hd := (factor_deriv U β x u).mul (generating_deriv hu ht x v u)
  convert hd using 1
  ring

theorem arrival_integral (hu : 0 < U) (ht : 0 ≤ t) (β : ℝ) (x : Named L)
    (v : List (Hop L)) :
    (∫ u in (0:ℝ)..β, factorAt U β x u * incoming U t x v u) =
      Real.exp (-(offset L (β*U))) * generating U t x v β -
        Real.exp (-β*U*potential (occupation x)) * (if v = [] then 1 else 0) := by
  have hf : Continuous (factorAt U β x) :=
    continuous_iff_continuousAt.mpr fun u => (factor_deriv U β x u).continuousAt
  have hs := (hf.mul (incoming_continuous hu ht x v)).intervalIntegrable (μ := volume) (0:ℝ) β
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => arrival_deriv hu ht β x v u) hs,
    factor_formula U β x β]
  simp only [sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul,factorAt,sub_zero,generating,
    series_zero,coeff_zero]

theorem ordered_eq (hu : 0 < U) (ht : 0 ≤ t) (x : Named L) (v : List (Hop L)) (β : ℝ) :
    ordered U t β x v = Real.exp (-(offset L (β*U))) * generating U t x v β := by
  induction v generalizing x β with
  | nil =>
    have h := arrival_integral hu ht β x []
    simp only [incoming, mul_zero, intervalIntegral.integral_zero,ite_true,mul_one] at h
    rw [ordered]
    exact (sub_eq_zero.mp h.symm).symm
  | cons e v ih =>
    have h := arrival_integral hu ht β x (e::v)
    simp only [List.cons_ne_nil,↓reduceIte,mul_zero,sub_zero] at h
    rw [← h,ordered]
    split
    next he =>
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      rw [factor_formula,incoming,factor,ite_eq_left he,ih]
      ring
    next he =>
      simp only [incoming,factor,ite_eq_right he,zero_mul,mul_zero,intervalIntegral.integral_zero]

theorem ordered_continuous (hu : 0 < U) (ht : 0 ≤ t) (x : Named L) (v : List (Hop L)) :
    Continuous (fun u => ordered U t u x v) := by
  simp_rw [ordered_eq hu ht]
  exact (Continuous.rexp (by unfold offset; fun_prop)).mul (generating_continuous hu ht x v)

theorem holds_integrable (hu : 0 < U) (ht : 0 ≤ t) (β : ℝ) (x : Named L) (e : Hop L)
    (v : List (Hop L)) :
    IntervalIntegrable (fun u => Real.exp (-(β-u) * U * potential (occupation x)) *
      t * ordered U t u (updateLabel x e) v) volume 0 β := by
  refine Continuous.intervalIntegrable ?_ _ _
  have hc := ordered_continuous hu ht (updateLabel x e) v
  exact Continuous.mul (by fun_prop) hc

end Mott.Wind.Time
