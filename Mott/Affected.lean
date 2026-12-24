module

public import Mott.SplitJoin

/-! # Affected particles and long-cycle statuses that can change at a threshold -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {p t r : ℕ} {f g : Wiring p} {i j a b : Fin p}


def Long (t : ℕ) (f : Wiring p) (i : Fin p) := t < (orbit f i).card

def changeSet (t : ℕ) (f g : Wiring p) :=
  univ.filter fun i => ¬(Long t f i ↔ Long t g i)

theorem long_same (h : f.SameCycle i j) : Long t f i ↔ Long t f j := by
  rw [Long,Long,orbit_eq h]

theorem long_mono (h : Long t f i) (hr : r ≤ t) : Long r f i := lt_of_le_of_lt hr h

theorem orbit_apart (hn : ¬f.SameCycle i j) : Disjoint (orbit f i) (orbit f j) := by
  refine disjoint_left.mpr fun _ hi hj => hn ?_
  exact (mem_orbit.mp hi).trans (mem_orbit.mp hj).symm

theorem orbit_union (f : Wiring p) (i j a : Fin p) :
    a ∈ orbit f i ∪ orbit f j ↔ Live f {i,j} a := by
  simp [Live]

namespace FlipAt
variable (h : FlipAt f g i j)
include h

theorem union_eq : orbit f i ∪ orbit f j = orbit g i ∪ orbit g j := by
  ext a
  rw [orbit_union,orbit_union]
  have hi : i ∈ ({i,j} : Finset (Fin p)) := by simp
  have hj : j ∈ ({i,j} : Finset (Fin p)) := by simp
  exact ⟨h.live_mono (Arc.start hi).live (Arc.start hj).live,
    h.symm.live_mono (Arc.start hi).live (Arc.start hj).live⟩

theorem orbits_join (hn : ¬ f.SameCycle i j) :
    orbit g i = orbit f i ∪ orbit f j := by
  rw [h.union_eq,orbit_eq (h.join hn).same,union_idempotent]

theorem joined_size (hn : ¬ f.SameCycle i j) :
    (orbit g i).card = (orbit f i).card + (orbit f j).card := by
  rw [h.orbits_join hn,card_union_of_disjoint (orbit_apart hn)]

theorem outside_sub (ha : a ∉ orbit f i ∪ orbit f j) : orbit f a ⊆ orbit g a := by
  intro x hx
  have hs : f.SameCycle a x ∧ g.SameCycle a x := by
    refine follow (A := fun b => f.SameCycle a b ∧ g.SameCycle a b) ⟨.rfl,.rfl⟩
      (mem_orbit.mp hx) ?_
    rintro b ⟨hf,hg⟩
    have hi : b ≠ i := fun he => ha (mem_union_left _
      (mem_orbit.mpr (he ▸ hf.symm)))
    have hj : b ≠ j := fun he => ha (mem_union_right _
      (mem_orbit.mpr (he ▸ hf.symm)))
    exact ⟨hf.apply_right,by rw [← h.other b hi hj]; exact hg.apply_right⟩
  exact mem_orbit.mpr hs.2

theorem outside (ha : a ∉ orbit f i ∪ orbit f j) : orbit f a = orbit g a :=
  Subset.antisymm (h.outside_sub ha) (h.symm.outside_sub (by rwa [← h.union_eq]))

theorem unchanged (hn : ¬f.SameCycle i j) (ha : a ∈ orbit f i) (hl : Long t f i) :
    Long t f a ↔ Long t g a := by
  have hu : a ∈ orbit g i := by rw [h.orbits_join hn]; exact mem_union_left _ ha
  refine iff_of_true ((long_same (mem_orbit.mp ha)).mp hl)
    ((long_same (mem_orbit.mp hu)).mp ?_)
  rw [Long,h.joined_size hn]
  exact lt_of_lt_of_le hl (Nat.le_add_right _ _)

def clipped (t : ℕ) (f : Wiring p) (i : Fin p) :=
  if Long t f i then (∅ : Finset (Fin p)) else orbit f i

omit h in
theorem clipped_size (t : ℕ) (f : Wiring p) (i : Fin p) :
    (clipped t f i).card ≤ t := by
  unfold clipped Long; split
  · simp
  omega

theorem changes_join (hn : ¬f.SameCycle i j) (t : ℕ) :
    (changeSet t f g).card ≤ 2*t := by
  have hs : changeSet t f g ⊆ clipped t f i ∪ clipped t f j := by
    intro a ha
    have ht := (mem_filter.mp ha).2
    by_cases hu : a ∈ orbit f i ∪ orbit f j
    · rcases mem_union.mp hu with he|he
      · apply mem_union_left; rwa [clipped,ite_eq_right (fun hl => ht (h.unchanged hn he hl))]
      have hn' : ¬ f.SameCycle j i := fun h' => hn h'.symm
      apply mem_union_right
      rwa [clipped,ite_eq_right (fun hl => ht (h.swap.unchanged hn' he hl))]
    exact (ht (by rw [Long,Long,h.outside hu])).elim
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (clipped_size _ _ _) (clipped_size _ _ _)))

theorem changes (he : i ≠ j) (t : ℕ) : (changeSet t f g).card ≤ 2*t := by
  rcases h.cases he with h'|h'
  · exact h.changes_join h'.1 t
  have ht : changeSet t f g = changeSet t g f := by ext; simp [changeSet,iff_comm]
  rw [ht]
  exact h.symm.changes_join h'.2 t

end FlipAt
end Mott
