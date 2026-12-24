module

public import Winding.CircuitMask

/-! # One- and two-cycle tests for complete wire supports -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}

theorem single_iff (he : e ∈ T) :
    sealed f T ∧ (inside f T).card = 1 ↔ loop f e = T := by
  constructor
  · rintro ⟨hs,hn⟩
    have hx : loop f e ∈ inside f T := mem_filter.mpr ⟨listed _ _,hs.sub he⟩
    obtain ⟨U,hu⟩ := card_eq_one.mp hn
    rw [hu,mem_singleton] at hx
    have hh := hs.join
    simpa only [hu,joinSet,singleton_biUnion,id_eq,← hx] using hh
  intro h
  rw [← h]
  refine ⟨loop_closed (listed _ _),?_⟩
  have hh := inside_join (singleton_subset_iff.mpr (listed f e))
  simpa only [joinSet,singleton_biUnion,id_eq,card_singleton] using congrArg Finset.card hh

theorem twin_shape (h : Twin f T e) :
    inside f T = {loop f e,T \ loop f e} := by
  have hu : {loop f e,T \ loop f e} ⊆ loops f :=
    insert_subset (listed f e) (singleton_subset_iff.mpr h.2)
  simpa only [joinSet,biUnion_insert,singleton_biUnion,id_eq,union_sdiff_of_subset h.1]
    using inside_join hu

theorem off_ne (_h : Twin f T e) : loop f e ≠ T \ loop f e := by
  intro hn
  have h₁ := own f e
  have h₂ := hn ▸ h₁
  exact (mem_sdiff.mp h₂).2 h₁

theorem twin_iff (he : e ∈ T) :
    sealed f T ∧ (inside f T).card = 2 ↔ Twin f T e := by
  constructor
  · rintro ⟨hs,hn⟩
    have hx : loop f e ∈ inside f T := mem_filter.mpr ⟨listed _ _,hs.sub he⟩
    have hh : ((inside f T).erase (loop f e)).card = 1 := by
      rw [card_erase_of_mem hx,hn]
    obtain ⟨A,ha⟩ := card_eq_one.mp hh
    have hi : A ∈ (inside f T).erase (loop f e) := ha ▸ mem_singleton_self _
    have hm := mem_erase.mp hi
    have hd := (mem_filter.mp hm.2).1
    have hg := disjoint_of_other (mem_erase.mpr ⟨hm.1,hd⟩)
    have hu : loop f e ∪ A = T := by
      have ht := hs.join
      rw [← insert_erase hx,ha] at ht
      simpa only [joinSet,biUnion_insert,singleton_biUnion,id_eq] using ht
    have hy : T \ loop f e = A := by
      rw [← hu]
      ext x
      rw [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_left.mp hg h⟩⟩
    exact ⟨hs.sub he,by rwa [hy]⟩
  intro h
  rw [twin_shape h,card_pair (off_ne h)]
  exact ⟨h.closed,rfl⟩

theorem sealed_empty (f : Perm α) : inside f ∅ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro A ha
  obtain ⟨hh,ht⟩ := mem_filter.mp ha
  obtain ⟨x,_,rfl⟩ := mem_image.mp hh
  exact notMem_empty _ (ht (own _ _))

end Mott.Wind.Probe
