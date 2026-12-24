module

public import Winding.SliceSite

/-! # Flux and work estimates on each slice of the physical strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
variable {d n : ℕ} {G : Point → Prop}
variable {g c z : ℕ} [NeZero L]
variable {U P : Site L → ℝ}
variable {e : Axis}
variable {x₁ x₂ : Fin L} {y₁ y₂ z₁ z₂ : ℕ}

def slab (ℓ : Layout H) (i : Axis) (U : Site L → ℝ) (z : ℕ) (x : Fin L) (y : ℕ) :=
  U (point ℓ i x y z)

def sliceWork (ℓ : Layout H) (i : Axis) (U P : Site L → ℝ) (z : ℕ) :=
  work (slab ℓ i (altitude ℓ i (transverse i) U P) z) (slab ℓ i U z)

theorem flux (h : Climb ℓ g c z L) (ho : ℓ.o = fun _ => 2)
    (he : screened ℓ i U P) (z' : ℕ) :
    ∑ y ∈ range (stepSize ℓ), ∑ x, sliceWork ℓ i U P z' x y = ((stepSize ℓ/4:ℕ):ℝ) := by
  apply stokes _ _ (NeZero.pos L)
  · intro x
    have hy := point_y h (Nat.zero_le _) i x z'
    rw [Nat.add_zero] at hy
    rw [slab,altitude,height_bottom hy,Nat.cast_zero]
  intro x
  rw [slab,altitude,height_top h ho he (point_y h le_rfl i x z')]

theorem two_bonds (h : Climb ℓ g c z L) (hp : ∀ s, 0 ≤ P s)
    (hy : y₁ < stepSize ℓ) (hz : z₁ < stepSize ℓ) (i : Axis) (x : Fin L) (U : Site L → ℝ) :
    32*(L:ℝ)*sliceWork ℓ i U P z₁ x y₁ ≤
      (16*(L:ℝ))^2 * P (point ℓ i x y₁ z₁) + 1 +
      ((16*(L:ℝ))^2 * P (point ℓ i (finRotate L x) y₁ z₁) + 1) := by
  have hL : 3 ≤ L := by have := width_pos h; have := bottom_room h; omega
  have h₁ := point_strip h hy.le hz.le i x
  have h₂ := point_strip h hy hz.le i x
  have h₃ := point_strip h hy hz.le i (finRotate L x)
  have hd := point_up ℓ i x y₁ z₁
  have hr := point_right ℓ i x y₁ z₁
  have he := point_right ℓ i x (y₁+1) z₁
  have hv := point_up ℓ i (finRotate L x) y₁ z₁
  have h₄ := work_bound (e := transverse i) (U := U) h₂ h₁ ((sep_symm _ _).trans_le hd)
    ((sep_symm _ _).trans_le (hd.trans (by decide : 1 ≤ 2))) (by simp) hr (hp _)
  have h₅ := work_bound (e := transverse i) (U := U) h₂ h₃ he
    ((sep_triangle _ (point ℓ i x y₁ z₁) _).trans (Nat.add_le_add ((sep_symm _ _).trans_le hd) hr))
    ((sep_symm _ _).trans_le (hv.trans (by decide : 1 ≤ 2))) hv (hp _)
  rw [increment,point_seam hL] at h₄
  have hs : seam i (point ℓ i (finRotate L x) y₁ z₁)
      (point ℓ i (finRotate L x) (y₁+1) z₁) = 0 := by simp [seam]
  rw [increment,hs,add_zero] at h₅
  rw [sliceWork,work,mul_add]
  exact add_le_add h₄ h₅

theorem row_work (h : Climb ℓ g c z L) (hp : ∀ s, 0 ≤ P s)
    (hy : y₁ < stepSize ℓ) (hz : z₁ < stepSize ℓ) (i : Axis) (U : Site L → ℝ) :
    32*(L:ℝ)*(∑ x, sliceWork ℓ i U P z₁ x y₁) ≤
      2 * ((16*(L:ℝ))^2 * (∑ x, P (point ℓ i x y₁ z₁)) + L) := by
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => two_bonds h hp hy hz i x U)).trans_eq ?_
  have he := Equiv.sum_comp (finRotate L) (fun x => P (point ℓ i x y₁ z₁))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,he,two_mul]

end Passage
end Mott.Wind
