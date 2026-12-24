module

public import Winding.Flux

/-! # A linear lower bound from the disjoint parallel slices -/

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

def used (ℓ : Layout H) (i : Axis) (P : Site L → ℝ) (z : ℕ) :=
  ∑ y ∈ range (stepSize ℓ), ∑ x, P (point ℓ i x y z)

theorem one_slice (h : Climb ℓ g c z L) (ho : ℓ.o = fun _ => 2)
    (he : screened ℓ i U P) (hp : ∀ s, 0 ≤ P s) (hz : z₁ < stepSize ℓ) :
    (stepSize ℓ:ℝ) ≤ 256*L*used ℓ i P z₁ := by
  have hh : 32*(L:ℝ)*((stepSize ℓ/4:ℕ):ℝ) ≤
      2 * ((16*(L:ℝ))^2 * used ℓ i P z₁ + (stepSize ℓ:ℝ)*L) := by
    rw [← flux h ho he z₁,mul_sum]
    refine (sum_le_sum (fun y hy => row_work h hp (mem_range.mp hy) hz i U)).trans_eq ?_
    simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,used]
  have hw : (stepSize ℓ:ℝ) ≤ 8*((stepSize ℓ/4:ℕ):ℝ) := by
    have hn : stepSize ℓ ≤ 8*(stepSize ℓ/4) := by have := width_pos h; omega
    exact_mod_cast hn
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_mul_le_mul_left _ hl
  linarith only [hh,mul_le_mul_of_nonneg_left hw hl.le]

theorem all_used (h : Climb ℓ g c z L) (hp : ∀ s, 0 ≤ P s) (i : Axis) :
    ∑ r ∈ range (stepSize ℓ), used ℓ i P r ≤ ∑ s, P s := by
  let S := range (stepSize ℓ) ×ˢ (range (stepSize ℓ) ×ˢ (univ : Finset (Fin L)))
  let t : ℕ × ℕ × Fin L → Site L := fun v => point ℓ i v.2.2 v.2.1 v.1
  have hi : Set.InjOn t S := by
    rintro ⟨r,y,x⟩ hr ⟨r',y',x'⟩ hr' he
    simp only [S,mem_coe,mem_product,mem_range,mem_univ,and_true] at hr hr'
    obtain ⟨rfl,rfl,rfl⟩ := point_inj h hr.2.le hr'.2.le hr.1.le hr'.1.le he
    rfl
  have hs : ∑ r ∈ range (stepSize ℓ), used ℓ i P r = ∑ s ∈ S.image t, P s := by
    rw [sum_image hi]
    simp only [S,sum_product,t,used]
  rw [hs]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => hp s

theorem all_slices (h : Climb ℓ g c z L) (ho : ℓ.o = fun _ => 2)
    (he : screened ℓ i U P) (hp : ∀ s, 0 ≤ P s) :
    (stepSize ℓ:ℝ)^2 ≤ 256*L*∑ s, P s := by
  have hh := sum_le_sum (s := range (stepSize ℓ))
    (fun _ hy => one_slice h ho he hp (mem_range.mp hy))
  rw [sum_const,card_range,nsmul_eq_mul,← sq,← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (all_used h hp i) (by positivity))

theorem linear (h : Climb ℓ g c z L) (ho : ℓ.o = fun _ => 2)
    (he : screened ℓ i U P) (hp : ∀ s, 0 ≤ P s) :
    (L:ℝ) ≤ 256*(chartCount ℓ.b:ℝ)^2 * ∑ s, P s := by
  have hc : (L:ℝ) ≤ chartCount ℓ.b * (stepSize ℓ:ℝ) := by exact_mod_cast charts_cover h
  have ht := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow] at ht
  have hh := ht.trans (mul_le_mul_of_nonneg_left (all_slices h ho he hp) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos L) : 0 < (L:ℝ))
  linarith only [hh]

end Passage
end Mott.Wind
