module

public import Winding.PinTrail

/-! # Successors at a switch when both wirings are fully covered -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)

theorem rest_apart (hf : FlipAt f g x y) (h : covered f P) (h' : covered g P)
    (hn : ¬f.SameCycle x y) : rest q f P (f x) = rest q g P (f x) := by
  by_contra hm
  let bad := fun z => f.SameCycle x z ∧ rest q f P z ≠ rest q g P z
  have start : bad (f x) := ⟨Perm.sameCycle_apply_right.mpr .rfl,hm⟩
  obtain ⟨p,hp,he⟩ := h (f x)
  have hh : bad p := by
    refine follow start he.symm ?_
    rintro z ⟨hz,hw⟩
    by_cases hx : z = x
    · exact hx.symm ▸ start
    have hy : z ≠ y := by rintro rfl; exact hn hz
    have hnz : z ∉ P := fun he => hw ((rest_pin q he f).trans (rest_pin q he g).symm)
    refine ⟨Perm.sameCycle_apply_right.mpr hz,fun he => hw ?_⟩
    rw [rest_off q h hnz,rest_off q h' hnz,trail,trail,hf.other _ hx hy,he]
  exact hh.2 ((rest_pin q hp f).trans (rest_pin q hp g).symm)

theorem rest_same (hf : FlipAt f g x y) (hne : x ≠ y)
    (h : covered f P) (h' : covered g P) :
    rest q f P (f x) = rest q g P (f x) := by
  by_cases hn : f.SameCycle x y
  · have hh := (rest_apart q hf.symm.swap h' h
      (fun he => separate_flip hf hne hn he.symm)).symm
    rwa [hf.second] at hh
  exact rest_apart q hf h h' hn

def contrast (f : Perm α) (P : Finset α) (x y : α) :=
  rest q f P (f x) - rest q f P (f y)

omit [Fintype α] in
theorem contrast_swap (f : Perm α) (P : Finset α) (x y : α) :
    contrast q f P y x = -contrast q f P x y := by simp [contrast]

theorem contrast_full (hf : FlipAt f g x y) (hne : x ≠ y)
    (h : covered f P) (h' : covered g P) :
    contrast q f P x y = -contrast q g P x y := by
  rw [contrast,contrast,hf.first,hf.second,rest_same q hf hne h h',
    rest_same q hf.swap hne.symm h h',neg_sub]

end Mott.Wind.Pinned
