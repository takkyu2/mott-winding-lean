module

public import Winding.PinChance

/-! # Separating pins and the support left when one pin is removed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

open Probe
variable {α : Type} [Fintype α] {f : Perm α} {p x y : α} {P T B : Finset α}


def solo (f : Perm α) (P : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, y ∈ loop f x → x = y

def block (f : Perm α) (P : Finset α) (p : α) := missed f P ∪ loop f p

theorem block_closed (f : Perm α) (P : Finset α) (p : α) : sealed f (block f P p) := by
  intro x
  unfold block
  rw [mem_union,mem_union,mem_missed,mem_missed,loop_closed (listed _ _)]
  have he : Live f P (f x) ↔ Live f P x := by
    simp only [Live,Perm.sameCycle_apply_right]
  rw [he]

theorem disjoint_block (hp : p ∈ P) : Disjoint (missed f P) (loop f p) :=
  disjoint_left.mpr fun _ hx h => mem_missed.mp hx ⟨p,hp,mem_loop.mp h⟩

theorem block_tail (hp : p ∈ P) : block f P p \ loop f p = missed f P := by
  ext x
  have hn : x ∈ missed f P → x ∉ loop f p := fun hx => disjoint_left.mp (disjoint_block hp) hx
  constructor
  · intro h
    exact (mem_union.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2
  exact fun h => mem_sdiff.mpr ⟨mem_union_left _ h,hn h⟩

theorem mem_outer (ht : sealed f T) : loop f x ∈ outside f T ↔ x ∉ T := by
  rw [outside,mem_filter,and_iff_right (listed _ _),disjoint_left]
  exact ⟨fun h => h (own _ _),fun h _ hy hh => h (ht.sub hh (mem_loop.mpr (mem_loop.mp hy).symm))⟩

theorem join_outer (ht : sealed f T) : x ∈ joinSet (outside f T) ↔ x ∉ T := by
  rw [mem_join (show outside f T ⊆ loops f from filter_subset _ _),mem_outer ht]

def proper (P : Finset α) (p : α) (U : Finset (Finset α)) : Prop :=
  p ∉ joinSet U ∧
  (∀ x ∈ P, x ≠ p → x ∈ joinSet U) ∧
  (∀ C ∈ U, ∃ x ∈ P, x ∈ C) ∧
  ∀ C ∈ U, ∀ x ∈ P, ∀ y ∈ P, x ∈ C → y ∈ C → x = y

theorem proper_solo (h : proper P p (outside f T)) (ht : sealed f T) : solo f P := by
  intro x hx y hy hxy
  by_cases hn : x = p
  · subst x
    by_contra hne
    exact h.1 ((join_outer ht).mpr fun hh =>
      (join_outer ht).mp (h.2.1 y hy (Ne.symm hne)) (ht.sub hh hxy))
  exact h.2.2.2 _ ((mem_outer ht).mpr ((join_outer ht).mp (h.2.1 x hx hn)))
    _ hx _ hy (own _ _) hxy

end Mott.Wind.Pinned
