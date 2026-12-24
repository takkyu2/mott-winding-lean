module

public import Winding.OrbitTours
public import Winding.SupportStatement

/-! # Every configuration, permutation and collection of cycle winds lies in the support -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {r B β U t : ℝ} {x y : Named L} {v w : List (Hop L)}

variable {σ : Wiring (L^3)}

theorem lift_at_record {z : Sample L} (hz : record z = (σ,x,v))
    (i : Axis) (A : Finset (Particle L)) :
    lift z.2.2.2 i A = net v i A := by
  have he : steps z.2.2.2 = v := congrArg (fun p => p.2.2) hz
  rw [← preserved,he]
  rfl

theorem prescribed_sample (hl : 0 < L) (hr : 0 < r) (hb : 0 < B)
    (x : Named L) (σ : Wiring (L^3)) (k : Finset (Particle L) → Axis → ℤ) :
    ∃ z : Sample L, 0 < density r B z ∧ Prescribed x σ k z := by
  let : NeZero L := ⟨hl.ne'⟩
  obtain ⟨v,hv,he⟩ := reachable x (x ∘ σ)
  obtain ⟨z,hz,hrz⟩ := closed_sample hr hb hv he
  have hσ : z.2.1 = σ := congrArg Prod.fst hrz
  let m := fun A i => k A i - turn z.2.2.2 i A
  obtain ⟨w,hw,hc,hm⟩ := cycle_tours x σ m
  have hwv : legal x (w ++ v) := concatenate hw (by rwa [hc])
  have hh : endpoint x (w ++ v) = x ∘ σ := by rwa [end_append,hc]
  obtain ⟨u,hu,hru⟩ := closed_sample hr hb hwv hh
  have hτ : u.2.1 = σ := congrArg Prod.fst hru
  refine ⟨u,hu,congrArg (fun p => p.2.1) hru,hτ,fun A ha i => ?_⟩
  have ht := cycle_lift z.2 hz.ne' i A (by rwa [hσ])
  have ht' := cycle_lift u.2 hu.ne' i A (by rwa [hτ])
  have hlift : lift u.2.2.2 i A = (L:ℤ) * k A i := by
    rw [lift_at_record hru,net_append,hm A ha,← lift_at_record hrz,ht]
    unfold m
    ring
  exact ⟨mul_left_cancel₀ (by omega : (L:ℤ) ≠ 0) (ht'.symm.trans hlift),hlift⟩

open MeasureTheory in
theorem positive_event {P : Sample L → Prop} (hr : 0 ≤ r) (hb : 0 ≤ B)
    {z : Sample L} (hz : 0 < density r B z) (hp : P z) :
    0 < (gibbs L r B).real {z | P z} := by
  let : MeasureTheory.IsProbabilityMeasure (gibbs L r B) := gibbs_probability L hr hb
  have hs : ({z} : Set (Sample L)) ⊆ {w | P w} := Set.singleton_subset_iff.mpr hp
  exact (hz.trans_eq (gibbs_singleton hr hb z).symm).trans_le (measureReal_mono hs)

theorem support_fibers (hl : 0 < L) (hu : 0 < U) (ht : 0 < t) (hb : 0 < β)
    (x : Named L) (σ : Wiring (L^3)) (k : Finset (Particle L) → Axis → ℤ) :
    0 < (gibbs L (t/U) (β*U)).real {z | Prescribed x σ k z} ∧
    ∃ v, 0 < pathMass U t β (σ,x,v) ∧ ∀ A ∈ cycles σ, ∀ i : Axis,
      pathLift i (σ,x,v) A = L*k A i := by
  have hr := div_pos ht hu
  have hB := mul_pos hb hu
  obtain ⟨z,hz,hp⟩ := prescribed_sample hl hr hB x σ k
  refine ⟨positive_event hr.le hB.le hz hp,steps z.2.2.2,?_,fun A ha i => ?_⟩
  · rw [← path_marginal hu ht.le hb.le]
    exact positive_event (P := fun w => record w = (σ,x,steps z.2.2.2)) hr.le hB.le hz
      (by simp [record,hp.1,hp.2.1])
  exact (preserved _ _ _).trans (hp.2.2 A ha i).2

end Mott.Wind.Time
