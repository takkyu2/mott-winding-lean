module

public import Winding.PathLocal
public import Winding.MobileChart

/-! # Local witnesses with a prescribed density of failed tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}

def scar (d : ℕ) (A : Point → Prop) (U : Finset Point) :=
  U.card ≤ d * (U.filter (fun x => ¬ A x)).card

theorem scar_one : scar 1 A U ↔ ∀ x ∈ U, ¬ A x := by
  rw [scar,one_mul]
  constructor
  · intro h x hx
    exact (mem_filter.mp ((eq_of_subset_of_card_le (filter_subset _ _) h).symm ▸ hx :
      x ∈ U.filter fun x => ¬ A x)).2
  intro h
  rw [filter_true_of_mem h]

theorem scar_two : scar 2 A U ↔ ∃ V ∈ lots U, ∀ x ∈ V, ¬ A x := by
  constructor
  · intro h
    exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),h⟩,fun _ hx =>
      (mem_filter.mp hx).2⟩
  rintro ⟨V,hv,he⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
  exact h₂.trans (Nat.mul_le_mul_left 2 (card_le_card fun x hx =>
    mem_filter.mpr ⟨mem_powerset.mp h₁ hx,he x hx⟩))

theorem scar.join (hu : scar d A U) (hv : scar d A V) (h : Disjoint U V) :
    scar d A (U ∪ V) := by
  rw [scar,card_union_of_disjoint h,filter_union,
    card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)),Nat.mul_add]
  exact Nat.add_le_add hu hv

/-- The root of the binary tree must lie in D. All leaves must lie
in the given window, even when the allowed edge length is much larger. -/
def witness (b d : ℕ) (D : Finset Point) (A : Point → Prop) (k : ℕ) (V : Finset Point) :=
  ∃ X ∈ D ∩ V, ∃ U ∈ arena b k X, U ⊆ V ∧ scar d A U

def nearTree (b d r : ℕ) (D : Finset Point) (A : Point → Prop) (k : ℕ) (p : Point) :=
  witness b d D A k (ball r p)

theorem witness.mono (h : witness b d D A k U) (hs : U ⊆ V) : witness b d D A k V := by
  obtain ⟨X,hX,W,hw,hw',he⟩ := h
  exact ⟨X,inter_subset_inter Subset.rfl hs hX,W,hw,hw'.trans hs,he⟩

theorem nearTree.move (h : nearTree b d r D A k x) (hh : Near l p x) (he : l+r ≤ R) :
    nearTree b d R D A k p := by
  refine witness.mono h ?_
  exact fun _ hy => mem_ball.mpr ((hh.trans (mem_ball.mp hy)).mono he)

theorem tame_top (ha : Tame ℓ A) (hd : d ≤ 2) (V : Finset Point) :
    ¬ witness ℓ.b d ℓ.blocks A ℓ.n V := by
  rintro ⟨X,hX,U,hw,_,hs⟩
  exact ha.1 ⟨X,(mem_inter.mp hX).1,U,hw,scar_two.mp
    (le_trans hs (Nat.mul_le_mul_right _ hd))⟩

theorem witness_clear (hc : calm ℓ A) (V : Finset Point) :
    ¬ witness ℓ.b 1 ℓ.blocks A ℓ.n V := by
  rintro ⟨X,hX,U,hw,_,hs⟩
  exact hc X (mem_inter.mp hX).1 ⟨U,hw,scar_one.mp hs⟩

end Mott.Wind.Shell
