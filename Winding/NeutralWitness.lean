module

public import Winding.StrictMoments

/-! # Total winding, configuration and permutation do not determine the single-cycle windings -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {r B β U t : ℝ} {x y : Named L} {v w : List (Hop L)}

theorem neutral_examples (hl : 2 ≤ L) (hr : 0 < r) (hb : 0 < B) (x : Named L) :
    0 < (gibbs L r B).real {z | z.2.2.1 = x ∧ z.2.1 = 1 ∧ ∀ i : Axis, opposed i z} ∧
    0 < (gibbs L r B).real {z | z.2.2.1 = x ∧ z.2.1 = 1 ∧ neutral z ∧
      ∀ i : Axis, withinCycle i z = 0} := by
  have hh : 0 < L := by omega
  have hn : 2 ≤ L^3 := hl.trans (Nat.le_self_pow (by decide) _)
  let a : Particle L := ⟨0,by omega⟩
  let b : Particle L := ⟨1,by omega⟩
  have hn' : ({a} : Finset (Particle L)) ≠ {b} := by
    rw [Ne,singleton_inj]
    exact fun h => absurd (congrArg Fin.val h) (by decide : ¬ (0:ℕ) = 1)
  let k := fun (A : Finset (Particle L)) (_ : Axis) =>
    (if A = {a} then (1:ℤ) else 0) - (if A = {b} then (1:ℤ) else 0)
  constructor
  · obtain ⟨z,hz,hp⟩ := prescribed_sample hh hr hb x 1 k
    refine positive_event hr.le hb.le hz ⟨hp.1,hp.2.1,fun i => ?_⟩
    refine ⟨fun j => ?_,{a},by rw [hp.2.1]; exact fixed_cycle _,
      {b},mem_erase.mpr ⟨hn'.symm,by rw [hp.2.1]; exact fixed_cycle _⟩,?_,?_⟩
    · rw [prescribed_total hp]
      simp [k,sum_sub_distrib,fixed_cycle]
    · rw [prescribed_turns hh hp i (fixed_cycle a)]
      simp [k,hn']
    rw [prescribed_turns hh hp i (fixed_cycle b)]
    simp [k,hn'.symm]
  obtain ⟨z,hz,hp⟩ := prescribed_sample hh hr hb x 1 (fun _ _ => 0)
  refine positive_event hr.le hb.le hz ⟨hp.1,hp.2.1,fun j => ?_,fun i => ?_⟩
  · rw [prescribed_total hp,sum_const_zero]
  rw [withinCycle,hp.2.1]
  refine sum_eq_zero fun A ha => ?_
  rw [prescribed_turns hh hp i ha]
  norm_num

end Mott.Wind.Time
