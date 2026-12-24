module

public import Winding.PathFiber
public import Winding.PathTurns
public import Winding.Direct

/-! # A normalized measure on pure hops with exactly the same two winding expectations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {r B β U t a d s C K b q : ℝ}

theorem path_total (L : ℕ) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 ≤ β) :
    HasSum (pathMass (L := L) U t β) 1 := by
  have h := probability L (div_nonneg ht hu.le) (mul_nonneg hb hu.le)
  simpa only [mul_one] using record_sum (L := L) hu ht hb (fun _ => 1) 1
    (by simpa only [mul_one] using h)

theorem path_marginal (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 ≤ β) (p : Spec.Path L) :
    (gibbs L (t/U) (β*U)).real {z | record z = p} = pathMass U t β p :=
  gibbs_event (P := fun z => record z = p) (div_nonneg ht hu.le) (mul_nonneg hb hu.le)
    (path_fiber hu ht hb p)

theorem from_path (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 ≤ β) (p : Spec.Path L)
    (hp : 0 < pathMass U t β p) :
    ∃ z : Sample L, 0 < density (t/U) (β*U) z ∧ record z = p := by
  by_contra! hn
  apply hp.not_ge
  refine hasSum_le (fun z => ?_) (path_fiber hu ht hb p) hasSum_zero
  split
  next h => exact le_of_not_gt (fun hz => hn z hz h)
  exact le_rfl

theorem ordered_time : Spec.OrderedTime := by
  intro L hl U t β hu ht hb
  refine ⟨holds_integrable hu ht β,path_total L hu ht hb.le,fun p => ?_,
    record_sum hu ht hb.le,fun i => ?_⟩
  · have hm := path_marginal hu ht hb.le p
    refine ⟨hm ▸ MeasureTheory.measureReal_nonneg,hm,fun hp => ?_⟩
    obtain ⟨z,hz,rfl⟩ := from_path hu ht hb.le p hp
    exact record_support z hz
  obtain ⟨_,_,_,_,_,_,hi,hj,_⟩ := physical_finite L hl U t β hu ht hb i
  exact ⟨record_sum hu ht hb.le (pathSelf i) _ (by simpa only [record_self] using hi),
    record_sum hu ht hb.le (pathCross i) _ (by simpa only [record_cross] using hj)⟩

end Mott.Wind.Time
