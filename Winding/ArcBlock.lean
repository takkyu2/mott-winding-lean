module

public import Winding.ArcOutside

/-! # An exact removal identity at any given isolated pin -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

open Probe
variable {α : Type} [Fintype α] {f : Perm α} {p x y : α} {P T B : Finset α}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)


theorem block_iff (hp : p ∈ P) : loop f p = block f P p ↔ covered f P := by
  constructor
  · intro he x
    by_contra hn
    have hx := mem_missed.mpr hn
    exact disjoint_left.mp (disjoint_block (f := f) hp) hx (he.symm ▸ mem_union_left _ hx)
  intro hc
  have he : missed f P = ∅ := by ext x; simp [hc x]
  rw [block,he,empty_union]

theorem block_one (hp : p ∈ P) (f : Perm α) :
    boxed (block f P p) (oneShare D h) f =
      flag (covered f P) * halfNorm D h (loop f p) := by
  rw [boxed_one D h (show p ∈ block f P p from mem_union_right _ (own f p)),block_iff hp]
  by_cases hc : covered f P
  · rw [← (block_iff hp).mpr hc,mul_comm]
  rw [flag_zero hc,zero_mul,mul_zero]

theorem block_two (hp : p ∈ P) (f : Perm α) :
    boxed (block f P p) (twoShare D h) f =
      flag (missed f P ∈ loops f) * bridge D h (missed f P) (loop f p) ^ 2 := by
  have he : Twin f (block f P p) p ↔ missed f P ∈ loops f := by
    rw [Twin,block_tail hp,and_iff_right (show loop f p ⊆ block f P p from subset_union_right)]
  rw [boxed_two D h (show p ∈ block f P p from mem_union_right _ (own f p)),he,block_tail hp,block,
    bridge_flow D h (disjoint_block hp)]
  by_cases hm : missed f P ∈ loops f <;> simp [flag,hm]

theorem solo_balance (hb : D.Built) (hp : p ∈ P) :
    (fair ι).law.eval (fun a => flag (solo (D.run a) P) *
      (flag (covered (D.run a) P) * halfNorm D h (loop (D.run a) p))) =
    (fair ι).law.eval (fun a => flag (solo (D.run a) P) *
      (flag (missed (D.run a) P ∈ loops (D.run a)) *
      bridge D h (missed (D.run a) P) (loop (D.run a) p) ^ 2)) := by
  let F := fun U => oneShare D h U - twoShare D h U
  let G := fun U => flag (proper P p U)
  have hh (T : Finset α) (f : Perm α) :
      boxed T F f = boxed T (oneShare D h) f - boxed T (twoShare D h) f := by
    simp only [boxed,F]
    split <;> simp
  have hz (T : Finset α) :
      (fair ι).law.eval (fun a => boxed T F (D.run a) * G (outside (D.run a) T)) = 0 := by
    apply external_zero D T F G hb
    simp_rw [hh]
    rw [Weighted.eval_sub,local_isometry D h hb,sub_self]
  rw [← sub_eq_zero,← Weighted.eval_sub]
  have eq (f : Perm α) := outer_sum hp f F
  simp_rw [← mul_sub,← block_one D h hp,← block_two D h hp,← hh,← eq]
  rw [Weighted.eval_sum _ _ (fun T a => boxed T F (D.run a) * G (outside (D.run a) T))]
  exact sum_eq_zero fun T _ => hz T

end Mott.Wind.Pinned
