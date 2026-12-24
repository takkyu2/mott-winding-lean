module

public import Winding.DetectPairs

/-! # The variation of the current field costs the mean weighted resistance -/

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

def tax (χ : Finset α → ℝ) (p : α) (L : ℝ) (T : Finset α) :=
  χ T ^ 2 * billAt D q p T / (L + powerAt D q p T)

def spread (χ : Finset α → ℝ) (p : α) (L : ℝ) :=
  (fair ι).law.eval fun c => tax D q χ p L (loop (D.run c) p)

def motion (χ : Finset α → ℝ) (p : α) :=
  (fair ι).law.eval fun c => sides (D.run c) p (oscill D χ)

theorem bill_nonneg (p : α) (T : Finset α) : 0 ≤ billAt D q p T := by
  have hr (x : α) : 0 ≤ resistance D T p p x := by
    refine div_nonneg (Weighted.eval_nonneg _ fun _ _ => ?_) (Weighted.event_nonneg _ _)
    split
    · exact add_nonneg (flag_nonneg _) (flag_nonneg _)
    exact le_rfl
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (add_nonneg (hr _) (hr _))

theorem tax_nonneg (χ : Finset α → ℝ) (p : α) (hL : 0 < L) (T : Finset α) :
    0 ≤ tax D q χ p L T := div_nonneg
  (mul_nonneg (sq_nonneg _) (bill_nonneg D q p T)) (add_nonneg hL.le (power_nonneg D q p T))

theorem changes_split (hb : D.Built) (hs : Screen D p ρ δ χ) (hL : 0 < L)
    (n : ℕ) (T : Finset α) :
    twins D T p (changes D q χ p L n T) ≤ 64 * (tax D q χ p L T * chance D T p) := by
  unfold changes
  rw [twins_mul]
  by_cases hz : χ T = 0
  · simp [hz,tax]
  obtain ⟨c,hc⟩ := hs.real T hz
  apply le_trans (mul_le_mul_of_nonneg_left (levels_variation D q hb hc hL n)
    (sq_nonneg (χ T)))
  unfold tax billAt powerAt
  exact le_of_eq (by ring)

theorem spread_bound (hb : D.Built) (hs : Screen D p ρ δ χ) (hL : 0 < L) (n : ℕ) :
    (fair ι).law.eval (fun c => sides (D.run c) p
      (fun A B => changes D q χ p L n (A ∪ B) B)) ≤ 64 * spread D q χ p L := by
  rw [← mean_two D p (changes D q χ p L n),spread,← mean_one D p (tax D q χ p L),mul_sum]
  exact sum_le_sum fun T _ => changes_split D q hb hs hL n T

end Mott.Wind.Detect
