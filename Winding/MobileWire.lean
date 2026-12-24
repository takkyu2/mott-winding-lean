module

public import Winding.MobileCriterion
public import Winding.FockCoords

/-! # A closed daughter may keep only its own free gates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
  {M S V : Finset ι} {U : Finset α} {d : ℝ}
omit [Fintype ι] [Fintype α] in
theorem pad_restore (S : Finset ι) (h : Apart S a b) :
    pad S a (Freeze.slice S b) = b := by
  funext i
  by_cases hi : i ∈ S
  · rw [pad_in _ _ hi]; rfl
  rw [pad_out _ _ hi,h i hi]

omit [Fintype ι] [Fintype α] in
theorem pad_mix_in (M S : Finset ι) (a : Toss ι) (b : Toss M) :
    Apart (M ∩ S) a (mix S a (pad M a b)) := by
  intro i hi
  by_cases he : i ∈ S
  · have hn : i ∉ M := fun h => hi (mem_inter.mpr ⟨h,he⟩)
    simp [mix,he,pad_out _ _ hn]
  simp [mix,he]

theorem live_inside (hb : D.Built) (hs : sealed (D.run a) U) :
    live D U p M a ↔ live D U p (M ∩ gates D U) a := by
  refine ⟨?_,live_mono D inter_subset_left⟩
  rintro ⟨c,hc⟩
  let x := pad M a c
  let S := gates D U
  change loop (D.run x) p = U at hc
  have hp : p ∈ U := hc ▸ own _ _
  obtain ⟨ht,hn⟩ := (single_iff hp).mpr hc
  refine ⟨Freeze.slice (M ∩ S) (mix S a x),?_⟩
  change loop (D.run (pad (M ∩ S) a (Freeze.slice (M ∩ S) (mix S a x)))) p = U
  rw [pad_restore _ (pad_mix_in _ _ _ _),← single_iff hp]
  refine ⟨(mask_sealed D hb (mix_apart S a x)).mp hs,?_⟩
  rw [inside_fixed D hb hs ht,show mix S x x = x by funext i; simp [mix]]
  exact hn

omit [Fintype ι] [Fintype α] in
theorem pad_inner (h : S ⊆ M) (a : Toss ι) (b : Toss S) :
    (circuit D S a).run b =
      (circuit D M a).run (Freeze.slice M (pad S a b)) := by
  change D.run (pad S a b) = D.run (pad M a (Freeze.slice M (pad S a b)))
  rw [pad_restore _ (fun i hi => pad_apart S a b i fun he => hi (h he))]

end Mott.Wind.Mobile
