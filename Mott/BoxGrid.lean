module

public import Mott.Cubic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev

/-! # Nonperiodic columns in a cube -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid
variable {b : ℕ} {i j : Axis} {x y z : Site b} {A : Finset (Site b)}


def Aligned (i : Axis) (x y : Site b) := ∀ j, j ≠ i → x j = y j

def Step (i : Axis) (x y : Site b) := Aligned i x y ∧ (x i).val + 1 = (y i).val

def Across (i : Axis) (x y : Site b) :=
  Aligned i x y ∧ (x i).val+1 = b ∧ (y i).val = 0

def line (i : Axis) (x : Site b) := univ.image (Function.update x i)

theorem mem_line : y ∈ line i x ↔ Aligned i x y := by
  constructor
  · intro h; obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact fun _ hj => by simp [hj]
  intro h
  refine mem_image.mpr ⟨y i,mem_univ _,?_⟩
  funext j
  by_cases he : j = i
  · subst j; simp
  simp [he,h j he]

@[simp] theorem on_line (i : Axis) (x : Site b) : x ∈ line i x :=
  mem_line.mpr fun _ _ => rfl

theorem Aligned.symm (h : Aligned i x y) : Aligned i y x := fun _ hj => (h _ hj).symm

theorem Aligned.trans (h : Aligned i x y) (h' : Aligned i y z) : Aligned i x z :=
  fun _ hj => (h _ hj).trans (h' _ hj)

theorem Aligned.ext (h : Aligned i x y) (he : (x i).val = (y i).val) : x = y := by
  funext j
  rcases eq_or_ne j i with rfl|hn
  · exact Fin.ext he
  exact h j hn

theorem Aligned.lines (h : Aligned i x y) : line i x = line i y := by
  ext z; rw [mem_line,mem_line]
  exact ⟨h.symm.trans,h.trans⟩

theorem on_update (x : Site b) (i : Axis) (a : Fin b) : Aligned i x (Function.update x i a) :=
  mem_line.mp (mem_image.mpr ⟨_,mem_univ _,rfl⟩)

theorem line_size (i : Axis) (x : Site b) : (line i x).card ≤ b :=
  card_image_le.trans_eq (by simp)

theorem cross_axes (h : Aligned i x y) (h' : Aligned j x y) (hn : x ≠ y) : i = j := by
  by_contra he; exact hn (h.ext (congrArg Fin.val (h' _ he)))

def blocked (i : Axis) (A : Finset (Site b)) := Aᶜ.biUnion (line i)

theorem blocked_size (i : Axis) (h : Aᶜ.card ≤ 2) : (blocked i A).card ≤ 2*b :=
  (card_biUnion_le_card_mul _ _ _ (fun x _ => line_size i x)).trans (Nat.mul_le_mul_right _ h)

theorem clear (h : x ∉ blocked i A) : line i x ⊆ A := by
  intro y hy
  by_contra hn
  exact h (mem_biUnion.mpr ⟨y,mem_compl.mpr hn,mem_line.mpr (mem_line.mp hy).symm⟩)

theorem open_axis (h : Aᶜ.card ≤ 2) (hx : x ∈ A) : ∃ i, line i x ⊆ A := by
  by_contra! hn
  have hh (i) : ∃ y ∈ Aᶜ, Aligned i x y := by
    obtain ⟨y,hy,h'⟩ := not_subset.mp (hn i)
    exact ⟨y,mem_compl.mpr h',mem_line.mp hy⟩
  choose f hf hg using hh
  have hi : Function.Injective f := by
    intro i j he
    have ha := hg i
    rw [he] at ha
    exact cross_axes ha (hg j) (fun e => mem_compl.mp (hf j) (e ▸ hx))
  have hl := card_le_card (show univ.image f ⊆ Aᶜ by
    intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact hf i)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hl
  omega

theorem center (hb : 3 ≤ b) (h : Aᶜ.card ≤ 2) :
    ∃ z : Site b, ∀ (y : Site b) i, y i = z i → y ∈ A := by
  have hh (i : Axis) : ∃ a, a ∉ Aᶜ.image (fun y => y i) := by
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
      (show (Aᶜ.image (fun y => y i)).card < (univ : Finset (Fin b)).card by
        rw [card_univ,Fintype.card_fin]; exact lt_of_le_of_lt (card_image_le.trans h) hb)
    exact ⟨a,ha⟩
  choose z hz using hh
  refine ⟨z,fun y i he => by_contra fun hn => hz i ?_⟩
  exact mem_image.mpr ⟨y,mem_compl.mpr hn,he⟩

end BoxGrid
end Mott
