module

public import Winding.RoadFlow

/-! # Summation by parts against the same voltage on every local representative -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Road
open Probe BoxGrid Chime Atlas Passage
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι]
  {L H g c z n k : ℕ} [NeZero L] {ℓ : Layout H} {i : Axis}
  {x y s t : Site L} {Q : Finset α → Site L → ℕ} {J C K : ℝ}
  {T A : Finset α} {u : ℕ → Site L}
variable {E : Site L → Site L → Finset α → ι → ℝ} {b : Site L → ι → ℝ}
  {W : ι → ℝ} {U : Site L → ℝ}


def Reads (Q : Finset α → Site L → ℕ) (E : Site L → Site L → Finset α → ι → ℝ)
    (T : Finset α) (i : Axis) (W : ι → ℝ) (U : Site L → ℝ) :=
  ∀ x, Q T x ≠ 0 → ∀ s, separation x s ≤ 2 → ∀ t, separation s t ≤ 1 →
    ∑ j, E s t T j * W j = increment i U s t

omit [Fintype α] [NeZero L] in
theorem Reads.paid (he : Reads Q E T i W U) (hs : Passage.strip ℓ i x)
    (ht : Passage.strip ℓ i y) (hd : separation x y ≤ 1)
    (hx : separation x s ≤ 2) (hy : separation y s ≤ 2) (hst : separation s t ≤ 1) :
    (profile ℓ i Q T x - profile ℓ i Q T y) * (∑ j, E s t T j * W j) =
      (profile ℓ i Q T x - profile ℓ i Q T y) * increment i U s t := by
  by_cases h : Q T x = 0
  · by_cases h' : Q T y = 0
    · have hs' := height_le_one (Q := Q) (A := T) hs ht hd
      have ht' := height_le_one (Q := Q) (A := T) ht hs ((sep_symm _ _).trans_le hd)
      simp only [h,h',Nat.cast_zero,mul_zero,zero_add] at hs' ht'
      rw [le_antisymm hs' ht',sub_self,zero_mul,zero_mul]
    rw [he _ h' _ hy _ hst]
  rw [he _ h _ hx _ hst]

omit [Fintype α] in
theorem cell (h : Climb ℓ g c z L) (he : Reads Q E T i W U)
    (v : Tile L) (hv : v ∈ tiles ℓ L) :
    (profile ℓ i Q T (corner ℓ i false true v) - profile ℓ i Q T (corner ℓ i false false v)) *
      (∑ j, E (corner ℓ i false false v) (corner ℓ i true false v) T j * W j) +
    (profile ℓ i Q T (corner ℓ i false true v) - profile ℓ i Q T (corner ℓ i true true v)) *
      (∑ j, E (corner ℓ i true false v) (corner ℓ i true true v) T j * W j) =
    work (slab ℓ i (profile ℓ i Q T) v.1) (slab ℓ i U v.1) v.2.2 v.2.1 := by
  have hl : 3 ≤ L := by have := width_pos h; have := bottom_room h; omega
  have hu := (sep_symm _ _).trans_le (vertical ℓ i false v)
  have hd := (sep_symm _ _).trans_le (vertical ℓ i true v)
  have ha := (sep_triangle _ _ _).trans (Nat.add_le_add hu (horizontal ℓ i false v))
  rw [he.paid (corner_strip h hv i false true) (corner_strip h hv i false false)
    hu (hu.trans (by decide : 1 ≤ 2)) (by simp) (horizontal ℓ i false v)]
  rw [he.paid (corner_strip h hv i false true) (corner_strip h hv i true true)
    (horizontal ℓ i true v) ha (hd.trans (by decide : 1 ≤ 2)) (vertical ℓ i true v)]
  simp only [corner,Bool.false_eq_true,ite_false,ite_true,increment,point_seam hl]
  simp [work,slab,seam]

omit [Fintype α] [NeZero L] in
theorem bundle_power (F : Tile L → Finset α → ι → ℝ) (v : Finset α → ℝ)
    (R : Finset α → Site L → ℝ) (a d : Tile L → Site L) (W : ι → ℝ) (T : Finset α) :
    ∑ j, bundle (tiles ℓ L) v R a d F T j * W j =
      v T * ∑ y ∈ tiles ℓ L, (R T (a y) - R T (d y)) * ∑ j, F y T j * W j := by
  simp only [bundle,localSum,product,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

def yieldArea (ℓ : Layout H) := (stepSize ℓ:ℝ) * ((stepSize ℓ/4:ℕ):ℝ)

omit [Fintype α] in
theorem field_work (h : Climb ℓ g c z L) (hk : 0 ≤ K) (he : Reads Q E T i W U) :
    ∑ j, fieldFor ℓ i Q K E T j * W j = duty ℓ i Q K T * yieldArea ℓ := by
  simp only [fieldFor,Pi.add_apply,add_mul,sum_add_distrib,bundle_power]
  rw [← mul_add,← sum_add_distrib]
  by_cases ht : duty ℓ i Q K T = 0
  · simp [ht]
  apply congrArg (duty ℓ i Q K T * ·)
  rw [sum_congr rfl (cell h he)]
  have hv (r : ℕ) :
      ∑ k ∈ range (stepSize ℓ), ∑ j, work (slab ℓ i (profile ℓ i Q T) r)
        (slab ℓ i U r) j k = ((stepSize ℓ/4:ℕ):ℝ) := by
    apply stokes _ _ (NeZero.pos L)
    · intro j
      have hm := point_y h (Nat.zero_le _) i j r
      rw [Nat.add_zero] at hm
      exact profile_zero hm
    intro j
    exact profile_upper h hk ht (point_y h le_rfl i j r)
  simp only [tiles,sum_product,hv,sum_const,card_range,nsmul_eq_mul,yieldArea]

end Mott.Wind.Road
