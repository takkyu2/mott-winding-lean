module

public import Winding.ArcSector

/-! # Isolating the only admissible support for a marked cycle and a missed cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

open Probe
variable {α : Type} [Fintype α] {f : Perm α} {p x y : α} {P T B : Finset α}


theorem proper_block (h : proper P p (outside f T)) (ht : sealed f T) :
    T = block f P p := by
  have hp : p ∈ T := of_not_not fun hh => h.1 ((join_outer ht).mpr hh)
  ext x
  rw [block,mem_union,mem_missed]
  constructor
  · intro hx
    by_cases he : x ∈ loop f p
    · exact Or.inr he
    left
    rintro ⟨y,hy,hxy⟩
    by_cases hn : y = p
    · exact he (hn ▸ mem_loop.mpr hxy)
    exact (join_outer ht).mp (h.2.1 y hy hn) (ht.sub hx (mem_loop.mpr hxy.symm))
  rintro (hn|hl)
  · by_contra hh
    obtain ⟨y,hy,hy'⟩ := h.2.2.1 _ ((mem_outer ht).mpr hh)
    exact hn ⟨_,hy,(mem_loop.mp hy').symm⟩
  exact ht.sub hp hl

theorem proper_of_solo (hs : solo f P) (hp : p ∈ P) :
    proper P p (outside f (block f P p)) := by
  have ht := block_closed f P p
  refine ⟨fun h => (join_outer ht).mp h (mem_union_right _ (own _ _)),?_,?_,?_⟩
  · intro x hx hn
    refine (join_outer ht).mpr fun h => ?_
    rcases mem_union.mp h with hm|hl
    · exact mem_missed.mp hm ⟨_,hx,.rfl⟩
    exact hn (hs p hp x hx hl).symm
  · intro C hc
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
    have hv : Live f P x := of_not_not fun h =>
      (mem_outer ht).mp hc (mem_union_left _ (mem_missed.mpr h))
    obtain ⟨y,hy,he⟩ := hv
    exact ⟨_,hy,mem_loop.mpr he.symm⟩
  intro C hc x hx y hy h₁ h₂
  exact hs x hx y hy (by rw [identify (mem_filter.mp hc).1 h₁]; exact h₂)

theorem outer_sum (hp : p ∈ P) (f : Perm α) (F : Finset (Finset α) → ℝ) :
    (∑ T : Finset α, boxed T F f * flag (proper P p (outside f T))) =
      flag (solo f P) * boxed (block f P p) F f := by
  rw [sum_eq_single_of_mem (block f P p) (mem_univ _),mul_comm]
  · have he : proper P p (outside f (block f P p)) ↔ solo f P :=
      ⟨fun h => proper_solo h (block_closed f P p),fun h => proper_of_solo h hp⟩
    rw [he]
  intro T _ hn
  by_cases ht : sealed f T
  · rw [flag_zero (fun h => hn (proper_block h ht)),mul_zero]
  rw [boxed,ite_eq_right ht,zero_mul]

end Mott.Wind.Pinned
