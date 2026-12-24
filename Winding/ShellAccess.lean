module

public import Winding.ShellRegion

/-! # Charging short access routes to the same localized energy -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}
variable {F : ℕ → Point → Prop} {f e : Point → ℝ} {σ v w C : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point}

theorem patch_debit (hb : 0 < b) (he : ∀ x, 0 ≤ e x)
    (hc : ∀ x, Near 1 p x → expense b e d x ≤ C)
    (hs : Sparse b d σ 1 J a₀)
    (ha : ∀ i ∈ J, Near 1 p (parent (b^d) (a₀ i))) :
    ∑ i ∈ J, e (a₀ i) ≤ 27 * C := by
  let y := parent (b^d) ∘ a₀
  have hh (x) (hx : x ∈ ball 1 p) :
      ∑ i ∈ J.filter (fun i => y i = x), e (a₀ i) ≤ C := by
    have hu := (hs.mono (filter_subset (fun i => y i = x) J)).energy hb
      (fun i hi => (mem_tiles (pow_pos hb _)).mpr ((mem_filter.mp hi).2 :
        parent (b^d) (a₀ i) = x)) he (Nat.zero_le d)
    simpa using hu.trans (by simpa using hc x (mem_ball.mp hx) :
      1 * (σ^0)^2 * expense b e d x ≤ C)
  have h₀ := (expense_nonneg he b d p).trans (hc p (Near.refl _ _))
  have hn : ((ball 1 p).card : ℝ) ≤ 27 := by exact_mod_cast (ball_card 1 p)
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ J, y i ∈ ball 1 p from
    fun i hi => mem_ball.mpr (ha i hi))]
  exact (sum_le_sum hh).trans (by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn h₀)

def accessCost (b : ℕ) (σ : ℝ) := 54 + 2 * traceCost b σ

theorem accessCost_pos (b : ℕ) (σ : ℝ) : 0 < accessCost b σ := by
  unfold accessCost
  have := traceCost_nonneg b σ
  positivity

theorem two_edges (x y z : ℝ) : (x-z)^2 ≤ 2*(x-y)^2 + 2*(y-z)^2 := by
  linarith only [sq_nonneg (x+z-2*y)]

namespace RoomAt
variable (h : RoomAt ℓ A E p k)
include h

theorem access (hc : Climb ℓ g u z L)
    (hf : Landscape ℓ.b (l+ℓ.d) ℓ.σ (summit ℓ A E l) f e)
    (he : localExpense ℓ l e p k C) {v₀ : ℕ → ℝ}
    (ha : ∀ i ∈ ringsAt ℓ.b k, ∃ x, marker ℓ A E p k l i x ∧ (v₀ i - f x)^2 ≤ e x) :
    ∑ i ∈ ringsAt ℓ.b k, (v₀ i - meanOn ℓ A E l f p k)^2 ≤ accessCost ℓ.b ℓ.σ * C := by
  choose! a₀ h₁ h₂ using ha
  have hs := h.sparse hc (f := parent (ℓ.b^l) ∘ a₀) (fun i hi => (h₁ i hi).1) (460*k)
  have hh := h.trace hc hf he h₁
  have hm := patch_debit ℓ.base_pos hf.positive he (hs.refine ℓ.growth) (fun i hi => by
    rw [pow_add,parent_mul]
    exact close_box (pow_pos ℓ.base_pos (460*k)) (h.sample_near hi (h₁ _ hi).1) le_rfl)
  refine (sum_le_sum (fun i hi => (two_edges (v₀ i) (f (a₀ i)) (meanOn ℓ A E l f p k)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h₂ i hi) zero_le_two) le_rfl))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hm zero_le_two)
    (mul_le_mul_of_nonneg_left hh zero_le_two)).trans_eq ?_
  unfold accessCost
  ring

end RoomAt

end Mott.Wind.Shell
