module

public import Winding.PinIsometry

/-! # Two pins placed at a single switch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)

theorem missed_pair (f : Perm α) (x y : α) :
    missed f {x,y} = univ \ (loop f x ∪ loop f y) := by ext; simp [Live]

theorem covered_iff : covered f P ↔ missed f P = ∅ := by
  simp [covered,Finset.eq_empty_iff_forall_notMem]

theorem pair_covered : covered f {x,y} ↔ loop f x ∪ loop f y = univ := by
  rw [covered_iff,missed_pair,sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Subset.antisymm (subset_univ _) h,fun h => h.symm ▸ subset_univ _⟩

theorem mass_pair (hf : FlipAt f g x y) (hne : x ≠ y) :
    flag (covered f {x,y}) = flag (loop f x = univ) + flag (loop g x = univ) := by
  have he {f g : Perm α} (hf : FlipAt f g x y) (hn : f.SameCycle x y) :
      flag (covered f {x,y}) = flag (loop f x = univ) + flag (loop g x = univ) := by
    have hg : loop g x ≠ univ := fun h =>
      separate_flip hf hne hn (mem_loop.mp (h.symm ▸ mem_univ _))
    rw [pair_covered,← loop_eq hn,union_idempotent,flag_zero hg,add_zero]
  by_cases hn : f.SameCycle x y
  · exact he hf hn
  rw [pair_covered,loop_change hf,← pair_covered,add_comm]
  exact he hf.symm (join_flip hf hn)

def sameTerm (f : Perm α) (x y : α) :=
  if Twin f univ x ∧ f.SameCycle x y then (∑ z ∈ univ \ loop f x, q z) ^ 2 else 0

theorem missed_pair_charge (hf : FlipAt f g x y) (hne : x ≠ y) :
    hidden q f {x,y} = sameTerm q f x y + sameTerm q g x y := by
  have he {f g : Perm α} (hf : FlipAt f g x y) (hn : f.SameCycle x y) :
      hidden q f {x,y} = sameTerm q f x y + sameTerm q g x y := by
    rw [hidden,missed_pair,← loop_eq hn,union_idempotent]
    simp only [sameTerm,hn,separate_flip hf hne hn,and_false,
      ite_false,and_true,add_zero,Twin,subset_univ,true_and]
  by_cases hn : f.SameCycle x y
  · exact he hf hn
  have hh : hidden q f {x,y} = hidden q g {x,y} := by
    have hsub : missed f {x,y} = missed g {x,y} := by rw [missed_pair,missed_pair,loop_change hf]
    have hp (z : α) (hz : z ∈ missed f {x,y}) : g z = f z := by
      have hn := disjoint_left.mp (disjoint_missed _ _) hz
      exact hf.other _ (by rintro rfl; exact hn (by simp)) (by rintro rfl; exact hn (by simp))
    have hmem : missed f {x,y} ∈ loops f ↔ missed f {x,y} ∈ loops g :=
      ⟨fun h => Probe.same_loop h (fun z hz => (hp z hz).symm),fun h => Probe.same_loop h hp⟩
    rw [hidden,hidden,← hsub]
    exact if_congr hmem rfl rfl
  rw [hh,add_comm]
  exact he hf.symm (join_flip hf hn)

end Mott.Wind.Pinned
