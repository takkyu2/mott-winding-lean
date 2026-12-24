module

public import Winding.StampPositive
public import Winding.StampTransfer
public import Winding.OrderedWQ

/-! # Continuous-time winding law and uniform cancellation on timed particle histories -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

theorem timed_observables (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β) (i : Axis) :
    timedI L U t β i = pathI L U t β i ∧ timedJ L U t β i = pathJ L U t β i := by
  obtain ⟨_,_,hx,hy,_⟩ := (path_law L hl U t β hu ht hb).2.2.2 i
  exact ⟨(transfer hl hu ht hb _ hx).2,(transfer hl hu ht hb _ hy).2⟩

theorem timed_law : Spec.TimedLaw := by
  intro L hl U t β hu ht hb
  obtain ⟨hi,hg⟩ := density_integral hl hu ht hb
  refine ⟨stamp_measurable _ _ _ _,stamp_nonneg hu ht hb,hi,hg,density_fibre hu ht hb,
    timed_probability hl hu ht hb,forget_map hl hu ht hb,nonempty_stamp hl hu ht hb,
    positive_stamp_iff hl hu ht hb,timed_support hl _ _ _,fun i => ?_⟩
  obtain ⟨hx,hy,hi,hj,hw,he,hd,hf,hg⟩ := (path_law L hl U t β hu ht hb).2.2.2 i
  obtain ⟨hi',_⟩ := transfer hl hu ht hb _ hi
  obtain ⟨hj',_⟩ := transfer hl hu ht hb _ hj
  obtain ⟨hw',he'⟩ := transfer hl hu ht hb _ hw
  obtain ⟨hX,hY⟩ := timed_observables hl hu ht hb i
  dsimp only
  rw [hX,hY]
  exact ⟨hx,hy,hi',hj',hw',he.trans he'.symm,hd,hf,hg,timed_moments hl hu ht hb i⟩

theorem timed_wq : Spec.TimedWQ := by
  obtain ⟨C,s₀,hC,h₀,h⟩ := ordered_wq
  refine ⟨C,s₀,hC,h₀,fun s hs => ?_⟩
  obtain ⟨R,a,d,L₀,hR,ha,hd,hL₀,hv,hq,ho⟩ := h s hs
  refine ⟨R,a,d,L₀,hR,ha,hd,hL₀,?_,?_,ho⟩
  · intro L hL U t β hu ht hb he hρ
    have hl : 0 < L := by omega
    obtain ⟨_,hg,hbnd⟩ := hv L hL U t β hu ht hb he hρ
    refine ⟨timed_probability hl hu ht.le hb,?_,fun i => ?_⟩
    · rw [← forget_map hl hu ht.le hb,measureReal_def,
        Measure.map_apply (forget_measurable L) (by trivial)] at hg
      exact hg
    obtain ⟨hx,hy⟩ := timed_observables hl hu ht.le hb i
    dsimp only
    rw [hx,hy]
    exact hbnd i
  intro ε hε
  filter_upwards [hq ε hε,eventually_gt_atTop 0] with L hh hl
  intro U t β hu ht hb he hρ i
  obtain ⟨hx,hy⟩ := timed_observables hl hu ht.le hb i
  rw [hx,hy]
  exact hh U t β hu ht hb he hρ i

end Mott.Wind.Time
