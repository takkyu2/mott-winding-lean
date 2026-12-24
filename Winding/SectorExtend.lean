module

public import Winding.ArcSum
public import Winding.FrozenStripe
public import Winding.ProbeCap

/-! # Inserting a disjoint exterior loop just before the root -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Sector
set_option synthInstance.maxSize 512

open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {x p : α} {A B T : Finset α}
  (D : Switches ι α) {a b c : Toss ι} (h : ι → ℝ) {K : ℝ}

def extendAt (f : Perm α) (p x : α) := (swap p x : Perm α) * f

omit [Fintype α] in
theorem post_flip (f : Perm α) (p x : α) :
    FlipAt f (extendAt f p x) (f.symm p) (f.symm x) := by
  refine ⟨?_,?_,fun y hy hy' => ?_⟩
  · simp [extendAt]
  · simp [extendAt]
  exact swap_apply_of_ne_of_ne (mt f.eq_symm_apply.mpr hy)
    (mt f.eq_symm_apply.mpr hy')

theorem extend_loop (hn : ¬ f.SameCycle p x) :
    loop (extendAt f p x) p = loop f p ∪ loop f x := by
  have hp : loop f (f.symm p) = loop f p :=
    identify (listed f p) ((loop_closed (listed f p) _).mp (by rw [apply_symm_apply]; exact own f p))
  have hx : loop f (f.symm x) = loop f x :=
    identify (listed f x) ((loop_closed (listed f x) _).mp (by rw [apply_symm_apply]; exact own f x))
  have hh : ¬f.SameCycle (f.symm p) (f.symm x) := by
    intro he
    have he' := loop_eq he
    rw [hp,hx] at he'
    exact hn (mem_loop.mp (he'.symm ▸ own f x))
  have hg := loop_join (post_flip f p x) hh
  rw [hp,hx] at hg
  have he' : p ∈ loop (extendAt f p x) (f.symm p) := by
    rw [hg]
    exact mem_union_left _ (own _ _)
  exact (identify (listed _ _) he').trans hg

theorem add_cut (hs : sealed f T) (hp : p ∈ T) (hx : x ∉ T) :
    let g := extendAt f p x
    let S := T ∪ loop f x
    (loop g p = S ↔ loop f p = T) ∧
    (Twin g S p ↔ Twin f T p) ∧ S \ loop g p = T \ loop f p := by
  have hn : ¬f.SameCycle p x := fun h => hx (hs.sub hp (mem_loop.mpr h))
  have hd : Disjoint T (loop f x) :=
    disjoint_left.mpr fun _ ht hl => hx (hs.sub ht (mem_loop.mpr (mem_loop.mp hl).symm))
  have he : (T ∪ loop f x) \ loop (extendAt f p x) p = T \ loop f p := by
    rw [extend_loop hn]
    apply Finset.ext
    intro z
    constructor
    · intro h
      obtain ⟨hz,hh⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨(mem_union.mp hz).resolve_right
        (fun h' => hh (mem_union_right _ h')),fun h' => hh (mem_union_left _ h')⟩
    intro h
    obtain ⟨hz,hh⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union_left _ hz,fun h' =>
      disjoint_left.mp hd hz ((mem_union.mp h').resolve_left hh)⟩
  have ht : loop (extendAt f p x) p ⊆ T ∪ loop f x := by
    rw [extend_loop hn]; exact union_subset_union (hs.sub hp) Subset.rfl
  have hv (z : α) (hz : z ∈ T \ loop f p) : extendAt f p x z = f z := by
    have h₁ : f z ≠ p := fun h => (mem_sdiff.mp hz).2
      ((loop_closed (listed f p) z).mp (by rw [h]; exact own f p))
    have h₂ : f z ≠ x := fun h => hx (h ▸ (hs z).mpr (mem_sdiff.mp hz).1)
    exact swap_apply_of_ne_of_ne h₁ h₂
  refine ⟨?_,?_,he⟩
  · rw [← sdiff_eq_empty_iff_subset.trans (show T ∪ loop f x ⊆ loop (extendAt f p x) p ↔
      loop (extendAt f p x) p = T ∪ loop f x from
      ⟨fun h => Subset.antisymm ht h,fun h => h.symm ▸ Subset.rfl⟩),he,sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Subset.antisymm (hs.sub hp) h,fun h => h.symm ▸ Subset.rfl⟩
  simp only [Twin,and_iff_right ht,and_iff_right (hs.sub hp),he]
  exact ⟨fun h => same_loop h hv,fun h => same_loop h (fun z hz => (hv z hz).symm)⟩

end Mott.Wind.Sector
