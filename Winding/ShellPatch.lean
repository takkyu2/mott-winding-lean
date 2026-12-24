module

public import Winding.ShellLevels

/-! # A three-dimensional trace bound localized to at most 27 top cubes -/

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

def traceCost (b : ℕ) (σ : ℝ) := 54 * BoxGrid.price b σ + 72

theorem traceCost_nonneg (b : ℕ) (σ : ℝ) : 0 ≤ traceCost b σ := by
  unfold traceCost
  have := BoxGrid.price_nonneg b σ
  positivity

theorem patch_trace (hf : Landscape b d σ F f e)
    (hc : ∀ x, Near 1 p x → F d x ∧ expense b e d x ≤ C)
    (hs : Sparse b d σ 1 J a₀)
    (ha : ∀ i ∈ J, Near 1 p (parent (b^d) (a₀ i)) ∧
      Inside b d (parent (b^d) (a₀ i)) F (a₀ i)) :
    ∑ i ∈ J, (f (a₀ i) - levels b F f d (parent (b^d) (a₀ i)))^2 ≤
      27 * (BoxGrid.price b σ * C) := by
  let y := parent (b^d) ∘ a₀
  have hh (x) (hx : x ∈ ball 1 p) :
      ∑ i ∈ J.filter (fun i => y i = x),
        (f (a₀ i) - levels b F f d (parent (b^d) (a₀ i)))^2 ≤ BoxGrid.price b σ * C := by
    have ha' (i) (hi : i ∈ J.filter (fun i => y i = x)) : Inside b d x F (a₀ i) := by
      rw [← (mem_filter.mp hi).2]
      exact (ha i (mem_filter.mp hi).1).2
    have hu := hf.trace (hs.mono (filter_subset _ _)) zero_le_one ha'
    rw [mul_one] at hu
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (hu.trans
      (mul_le_mul_of_nonneg_left (hc _ (mem_ball.mp hx)).2 (BoxGrid.price_nonneg _ _)))
    change (f (a₀ i) - levels b F f d (y i))^2 = _
    rw [(mem_filter.mp hi).2]
  have h₀ := (expense_nonneg hf.positive b d p).trans (hc p (Near.refl _ _)).2
  have hn : ((ball 1 p).card : ℝ) ≤ 27 := by
    exact_mod_cast (ball_card 1 p)
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ J, y i ∈ ball 1 p from
    fun i hi => mem_ball.mpr (ha i hi).1)]
  exact (sum_le_sum hh).trans (by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (mul_nonneg (BoxGrid.price_nonneg _ _) h₀))

theorem local_trace (hf : Landscape b d σ F f e)
    (hc : ∀ x, Near 1 p x → F d x ∧ expense b e d x ≤ C)
    (hs : Sparse b d σ 1 J a₀) (hm : (J.card:ℝ) ≤ (σ^d)^2)
    (ha : ∀ i ∈ J, Near 1 p (parent (b^d) (a₀ i)) ∧
      Inside b d (parent (b^d) (a₀ i)) F (a₀ i)) :
    ∑ i ∈ J, (f (a₀ i) - levels b F f d p)^2 ≤ traceCost b σ * C := by
  let y := fun i => levels b F f d (parent (b^d) (a₀ i))
  have h₀ : ∑ i ∈ J, (levels b F f d p - y i)^2 ≤ 36*C := by
    apply le_of_mul_le_mul_left _ (pow_pos (pow_pos hf.regime.positive d) 2)
    rw [mul_sum]
    have h₁ := sum_le_sum fun i hi => level_near_sq hf hc (ha i hi).1
    rw [sum_const,nsmul_eq_mul] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num)
      ((expense_nonneg hf.positive b d p).trans (hc p (Near.refl _ _)).2)))
  have hd (i) (_ : i ∈ J) : (f (a₀ i) - levels b F f d p)^2 ≤
      2 * (f (a₀ i) - y i)^2 + 2 * (levels b F f d p - y i)^2 := by
    linarith only [sq_nonneg (f (a₀ i) + levels b F f d p - 2*y i)]
  refine (sum_le_sum hd).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (patch_trace hf hc hs ha) zero_le_two)
    (mul_le_mul_of_nonneg_left h₀ zero_le_two)).trans_eq ?_
  unfold traceCost
  ring

end Mott.Wind.Shell
