module

public import Mott.Flux
public import Mott.Weighted

/-! # Each intermediate distance level must be represented on the open support -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

variable {L n m K : ℕ} [NeZero K] {a b x y : Site L} {h t r : ℝ}

def ringSep (a b : Fin L) : ℕ :=
  min (Nat.dist a.val b.val) (L - Nat.dist a.val b.val)

theorem ringSep_step (a b : Fin L) :
    ringSep a b ≤ ringSep a (finRotate L b) + 1 ∧
    ringSep a (finRotate L b) ≤ ringSep a b + 1 := by
  have he := rotate_lift b
  unfold ringSep Nat.dist
  split at he <;> omega

theorem ahead_sep (a x : Site L) (i : Axis) :
    separation a x ≤ separation a (ahead x i) + 1 ∧
    separation a (ahead x i) ≤ separation a x + 1 := by
  let f := fun j : Axis => ringSep (a j) (x j)
  let g := fun j : Axis => ringSep (a j) (ahead x i j)
  have he : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, g j := by
    refine sum_congr rfl fun j hj => ?_
    simp [f,g,ahead,(mem_erase.mp hj).1]
  change ∑ j, f j ≤ (∑ j, g j) + 1 ∧ ∑ j, g j ≤ (∑ j, f j) + 1
  rw [← add_sum_erase _ f (mem_univ i),← add_sum_erase _ g (mem_univ i),he]
  have hi : f i ≤ g i + 1 ∧ g i ≤ f i + 1 := by
    simpa [f,g,ahead] using ringSep_step (a i) (x i)
  omega

theorem cubic_sep (a : Site L) (he : y ∈ (cubicGraph L).hood x) :
    separation a x ≤ separation a y + 1 ∧ separation a y ≤ separation a x + 1 := by
  rcases mem_insert.mp he with rfl|he
  · omega
  obtain ⟨⟨z,i,_|_⟩,hh,rfl⟩ := mem_image.mp he
  · rw [← (mem_filter.mp hh).2]
    exact (ahead_sep a z i).symm
  · rw [← (mem_filter.mp hh).2]
    exact ahead_sep a z i

@[simp] theorem sep_self (x : Site L) : separation x x = 0 := by
  simp [separation,Nat.dist]

theorem sep_symm (x y : Site L) : separation x y = separation y x := by
  unfold separation; simp_rw [Nat.dist_comm (x _) (y _)]

theorem open_levels {z : Film (Site L) K n m} {B : Matrix (Site L) (Site L) ℝ}
    (hs : Supported (cubicGraph L) B) (hz : filmWeight B h t (openJoin a b) z ≠ 0) :
    range (separation a b) ⊆ (support z).image (fun c => separation a c.2) := by
  intro l hl
  have hd := mem_range.mp hl
  have hr := film_routed hs hz
  by_contra hn
  let φ := fun y => flag (separation a y ≤ l)
  have hφ (j i x k) : φ ((z j i x).2 k) = φ x := by
    by_cases he : (z j i x).2 k = x
    · rw [he]
    obtain ⟨hx,hy⟩ := hop_active he
    have h1 : separation a x ≠ l := fun e => hn (mem_image.mpr ⟨_,hx,e⟩)
    have h2 : separation a ((z j i x).2 k) ≠ l := fun e => hn (mem_image.mpr ⟨_,hy,e⟩)
    have he' := cubic_sep a (hr j i x k)
    have hi : separation a ((z j i x).2 k) ≤ l ↔ separation a x ≤ l := by omega
    unfold φ; rw [hi]
  have he := flux_plateau hz hφ
  unfold φ at he
  rw [flag_one (by simp : separation a a ≤ l),flag_zero (not_le.mpr hd)] at he
  exact one_ne_zero he

theorem open_distance {z : Film (Site L) K n m} {B : Matrix (Site L) (Site L) ℝ}
    (hs : Supported (cubicGraph L) B) (hz : filmWeight B h t (openJoin a b) z ≠ 0) :
    separation a b ≤ (support z).card := by
  simpa only [card_range] using (card_le_card (open_levels hs hz)).trans card_image_le

end Mott
