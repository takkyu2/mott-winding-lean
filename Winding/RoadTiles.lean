module

public import Winding.RoadStrip

/-! # The four corners of a primal cell, on all slices at once -/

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


abbrev Tile (L : ℕ) := ℕ × ℕ × Fin L

def tiles (ℓ : Layout H) (L : ℕ) : Finset (Tile L) :=
  range (stepSize ℓ) ×ˢ (range (stepSize ℓ) ×ˢ univ)

def corner (ℓ : Layout H) (i : Axis) (a b : Bool) (v : Tile L) : Site L :=
  point ℓ i (if a then finRotate L v.2.2 else v.2.2) (if b then v.2.1+1 else v.2.1) v.1

variable {v : Tile L}

omit [NeZero L] in
theorem in_tiles : v ∈ tiles ℓ L ↔ v.1 < stepSize ℓ ∧ v.2.1 < stepSize ℓ := by
  simp [tiles]

theorem corner_inj (h : Climb ℓ g c z L) (i : Axis) (a b : Bool) :
    Set.InjOn (corner (L := L) ℓ i a b) (tiles ℓ L) := by
  rintro ⟨r,y,x⟩ h₁ ⟨r',y',x'⟩ h₂ he
  simp only [mem_coe,in_tiles] at h₁ h₂
  simp only [corner] at he
  cases b <;> cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true] at he <;>
    obtain ⟨hx,hy,hz⟩ := point_inj h (by omega) (by omega) h₁.1.le h₂.1.le he <;>
    simp_all

theorem corner_strip (h : Climb ℓ g c z L) (hv : v ∈ tiles ℓ L) (i : Axis) (a b : Bool) :
    Passage.strip ℓ i (corner ℓ i a b v) := by
  obtain ⟨hz,hy⟩ := in_tiles.mp hv
  exact point_strip h (by split <;> omega) hz.le i _

theorem horizontal (ℓ : Layout H) (i : Axis) (b : Bool) (v : Tile L) :
    separation (corner ℓ i false b v) (corner ℓ i true b v) ≤ 1 :=
  point_right _ _ _ _ _

theorem vertical (ℓ : Layout H) (i : Axis) (a : Bool) (v : Tile L) :
    separation (corner ℓ i a false v) (corner ℓ i a true v) ≤ 1 :=
  point_up _ _ _ _ _

omit [Fintype α] [NeZero L] in
theorem height_le_one (hs : Passage.strip ℓ i s) (ht : Passage.strip ℓ i t)
    (hd : separation s t ≤ 1) :
    profile ℓ i Q A s ≤ (scale H : ℝ)*Q A s + profile ℓ i Q A t := by
  have hj : jump ℓ i s t := ⟨hs,ht,by have := ℓ.width; omega⟩
  unfold profile height
  exact_mod_cast one_step (Q A) (target ℓ i) (scale H) hj

omit [Fintype α] [NeZero L] in
theorem height_bound (hq : ∀ A x, Q A x ≤ 1) (hs : Passage.strip ℓ i s)
    (ht : Passage.strip ℓ i t) (hd : separation s t ≤ 1) :
    |profile ℓ i Q A s - profile ℓ i Q A t| ≤ scale H := by
  have hu (v) : (scale H:ℝ) * Q A v ≤ scale H :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (by exact_mod_cast hq A v)
  have h₁ := height_le_one (Q := Q) (A := A) hs ht hd
  have h₂ := height_le_one (Q := Q) (A := A) ht hs ((sep_symm _ _).trans_le hd)
  exact abs_le.mpr ⟨by linarith only [h₂,hu t],by linarith only [h₁,hu s]⟩

end Mott.Wind.Road
