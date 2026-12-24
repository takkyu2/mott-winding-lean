module

public import Mott.Board
public import Mott.Animals

/-! # A single bounded-degree neighborhood for every mesh -/

@[expose] public section
noncomputable section
open Classical Finset Matrix

namespace Mott

variable {S : Type} [DecidableEq S] {m : ℕ}

def Vicinity.cylinder (G : Vicinity S) (m : ℕ) : Vicinity (Cell S m) where
  hood c := insert (finRotate (m+1) c.1,c.2)
    (insert ((finRotate (m+1)).symm c.1,c.2) ((G.hood c.2).image (fun y => (c.1,y))))
  self := by
    rintro ⟨j,x⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨x,G.self x,rfl⟩))
  flip := by
    rintro ⟨j,x⟩ ⟨k,y⟩ he
    simp only [mem_insert, Prod.mk.injEq, mem_image] at he ⊢
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨y',hy,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨by simp, rfl⟩)
    · exact Or.inl ⟨by simp,rfl⟩
    · exact Or.inr (Or.inr ⟨x,G.flip hy,rfl,rfl⟩)

theorem Vicinity.cylinder_card (G : Vicinity S) {d : ℕ} (hd : ∀ x, (G.hood x).card ≤ d)
    (c : Cell S m) : ((G.cylinder m).hood c).card ≤ d + 2 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (hd c.2)) 1)) 1)

theorem Vicinity.spatial (G : Vicinity S) {x y : S} (h : y ∈ G.hood x) (j : Fin (m+1)) :
    (j,y) ∈ (G.cylinder m).hood (j,x) :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨_,h,rfl⟩))

theorem Vicinity.temporal (G : Vicinity S) (x : S) (j : Fin (m+1)) :
    (finRotate (m+1) j,x) ∈ (G.cylinder m).hood (j,x) :=
  mem_insert_self _ _

theorem Vicinity.consecutive (G : Vicinity S) (x : S) (j : Fin m) :
    (j.succ,x) ∈ (G.cylinder m).hood (j.castSucc,x) := by
  have he : finRotate (m+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
  rw [← he]
  exact G.temporal _ _

theorem Vicinity.periodic (G : Vicinity S) (x : S) (m : ℕ) :
    (0,x) ∈ (G.cylinder m).hood (Fin.last m,x) := by
  simpa only [finRotate_last] using G.temporal x (Fin.last m)

def Supported (G : Vicinity S) (B : Matrix S S ℝ) : Prop :=
  ∀ x y, B x y ≠ 0 → y ∈ G.hood x

theorem Supported.leg {G : Vicinity S} {B : Matrix S S ℝ} (hs : Supported G B)
    {t : ℝ} {x y : S} (h : Mott.leg B t x y ≠ 0) : y ∈ G.hood x := by
  by_cases e : x = y
  · subst y; exact G.self x
  exact hs x y fun he => h (by simp [Mott.leg,e,he])

variable {L : ℕ}

def cubicGraph (L : ℕ) : Vicinity (Site L) where
  hood x := insert x ((univ.filter fun e : Edge L => src e = x).image dst)
  self _ := mem_insert_self _ _
  flip := by
    intro x y h
    rcases mem_insert.mp h with rfl|h
    · exact mem_insert_self _ _
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv,_⟩ := reverse_edge e 0
    exact mem_insert_of_mem (mem_image.mpr ⟨reverseEdge L e, mem_filter.mpr ⟨mem_univ _,hu⟩,
      hv.trans (mem_filter.mp he).2⟩)

theorem cubicGraph_card (x : Site L) : ((cubicGraph L).hood x).card ≤ 7 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (src_six L x)) 1)

theorem cylinder_card (c : Cell (Site L) m) :
    (((cubicGraph L).cylinder m).hood c).card ≤ 9 :=
  (cubicGraph L).cylinder_card cubicGraph_card c

theorem cubicGraph_edge (e : Edge L) : dst e ∈ (cubicGraph L).hood (src e) :=
  mem_insert_of_mem (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)

theorem supported_traffic (k : Edge L → ℝ) : Supported (cubicGraph L) (traffic src dst k) := by
  intro x y h
  simp only [traffic, Matrix.sum_apply, single_apply] at h
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero h
  split at he
  · rename_i eq
    rw [← eq.1, ← eq.2]; exact cubicGraph_edge e
  · contradiction

end Mott
