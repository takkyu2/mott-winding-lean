module

public import Winding.Prescribed
public import Winding.EventSums

/-! # Strictly positive finite-volume self and total winding moments -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {r B β U t : ℝ} {x y : Named L} {v w : List (Hop L)}

theorem prescribed_total {σ : Wiring (L^3)} {k : Finset (Particle L) → Axis → ℤ}
    {z : Sample L} (hz : Prescribed x σ k z) (i : Axis) :
    winding z.2.2.2 i = ∑ C ∈ cycles σ, k C i := by
  rw [← turn_sum σ]
  exact sum_congr rfl fun C hc => (hz.2.2 C hc i).1

theorem prescribed_turns (hl : 0 < L) {σ : Wiring (L^3)} {k : Finset (Particle L) → Axis → ℤ}
    {z : Sample L} (hz : Prescribed x σ k z) (i : Axis) {C : Finset (Particle L)}
    (hc : C ∈ cycles σ) : turns i z.2.2.2 C = (k C i : ℝ) := by
  rw [turns,(hz.2.2 C hc i).2,Int.cast_mul,Int.cast_natCast]
  field_simp

theorem fixed_cycle (a : Particle L) : {a} ∈ cycles (1 : Wiring (L^3)) := by
  refine mem_image.mpr ⟨a,mem_univ _,?_⟩
  ext b
  simp [orbit,Perm.SameCycle,eq_comm]

theorem strict_moments (hl : 0 < L) (hr : 0 < r) (hb : 0 < B) (i : Axis) :
    0 < I L r B i ∧ 0 < I L r B i + J L r B i := by
  let a : Particle L := ⟨0,by positivity⟩
  let x : Named L := fun _ _ => ⟨0,hl⟩
  let k := fun (A : Finset (Particle L)) (_ : Axis) => if A = {a} then (1:ℤ) else 0
  obtain ⟨z,hz,hp⟩ := prescribed_sample hl hr hb x 1 k
  have ht : winding z.2.2.2 i = 1 := by
    rw [prescribed_total hp]
    simp [k,fixed_cycle]
  have hw : 0 < withinCycle i z := by
    unfold withinCycle
    rw [hp.2.1]
    refine lt_of_lt_of_le ?_ (single_le_sum (fun A _ => sq_nonneg (turns i z.2.2.2 A))
      (fixed_cycle a))
    rw [prescribed_turns hl hp i (fixed_cycle a)]
    simp [k]
  constructor
  · have h := within_sum hl hr.le hb.le i
    rw [← h.tsum_eq]
    exact (mul_pos hz hw).trans_le (h.summable.le_tsum z (fun u _ =>
      mul_nonneg (mass_nonneg hr.le hb.le _) (within_nonneg i u)))
  have h := joint_sum (L := L) hr.le hb.le i
  rw [← h.tsum_eq]
  refine lt_of_lt_of_le ?_ (h.summable.le_tsum z (fun u _ =>
    mul_nonneg (mass_nonneg hr.le hb.le _) (sq_nonneg _)))
  simpa [ht] using hz

end Mott.Wind.Time
