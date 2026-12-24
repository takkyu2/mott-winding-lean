module

public import Winding.DetectUpper

/-! # Removing the pointwise resistance bound by charging its weighted mean -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}
variable {χ : Finset α → ℝ} {J M P : ℝ}

def potential (ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (a w L : ℝ) (T : Finset α) :=
  χ T ^ 2 * flag (w ≤ netCharge ρ T ∧ L ≤ a * powerAt D q p T)

def opportunity (ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (a w L : ℝ) :=
  (fair ι).law.eval fun c => potential D q ρ χ p a w L (loop (D.run c) p)

theorem loss_scalar {E : ℝ} (hL : 0 < L) (ha : 0 < a) (hK : 0 < K)
    (hH : 0 ≤ H) (hm : L ≤ a*H) (hE : K*H < E) (x : ℝ) :
    x^2 ≤ (1+a)/K * (x^2*E/(L+H)) := by
  have hu : (L+H)*K ≤ (1+a)*E := by
    linarith only [mul_le_mul_of_nonneg_right hm hK.le,
      mul_le_mul_of_nonneg_left hE.le (by positivity : 0 ≤ 1+a)]
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg x)]

theorem potential_le (hs : Screen D p ρ δ χ) (hL : 0 < L) (ha : 0 < a) (hK : 0 < K)
    (w : ℝ) (T : Finset α) :
    potential D q ρ χ p a w L T ≤
      reward D q ρ χ p a K w L T + (1+a)/K * tax D q χ p L T := by
  have hn := mul_nonneg (show 0 ≤ (1+a)/K by positivity) (tax_nonneg D q χ p hL T)
  have hp : 0 ≤ reward D q ρ χ p a K w L T :=
    mul_nonneg (hs.low _) (flag_nonneg _)
  unfold potential
  by_cases he : w ≤ netCharge ρ T ∧ L ≤ a * powerAt D q p T
  swap
  · rw [flag_zero he,mul_zero]
    exact add_nonneg hp hn
  rw [flag_one he,mul_one]
  by_cases hk : billAt D q p T ≤ K * powerAt D q p T
  · refine le_add_of_le_of_nonneg ?_ hn
    have hh : helpful D (rooted D q p T) ρ p T a K w L (powerAt D q p T) :=
      ⟨he.1,he.2,hk⟩
    rw [reward,flag_one hh,mul_one,sq]
    exact mul_le_of_le_one_right (hs.low _) (hs.high _)
  exact le_add_of_nonneg_of_le hp
    (loss_scalar hL ha hK (power_nonneg D q p T) he.2 (lt_of_not_ge hk) (χ T))

theorem opportunity_le (hs : Screen D p ρ δ χ) (hL : 0 < L) (ha : 0 < a) (hK : 0 < K)
    (w : ℝ) :
    opportunity D q ρ χ p a w L ≤
      yieldAt D q ρ χ p a K w L + (1+a)/K * spread D q χ p L := by
  refine (Weighted.eval_mono _ fun c _ =>
    potential_le D q hs hL ha hK w (loop (D.run c) p)).trans_eq ?_
  rw [Weighted.eval_add,Weighted.eval_mul]
  rfl

end Mott.Wind.Detect
