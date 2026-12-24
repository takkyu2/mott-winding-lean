module

public import Winding.GuardGrowth
public import Winding.DetectFair

/-! # Restrict the weight to actual circuits and control its variation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open Probe Level Detect
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (q : α → ℝ) {ρ : α → ℝ}
  {v : Finset α → ℝ} {J M Z δ a K w L x b : ℝ}

structure Valid (ρ : α → ℝ) (δ J : ℝ) (v : Finset α → ℝ) : Prop where
  low : ∀ T, 0 ≤ v T
  high : ∀ T, v T ≤ 1
  long : ∀ T, v T ≠ 0 → 3*δ < netCharge ρ T
  step : Fluctuates v J

def actual (p : α) (v : Finset α → ℝ) (T : Finset α) :=
  if ∃ c, loop (D.run c) p = T then v T else 0

theorem screen (hv : Valid ρ δ J v) (p : α) : Detect.Screen D p ρ δ (actual D p v) where
  low := by intro T; unfold actual; split; exact hv.low _; exact le_rfl
  high := by intro T; unfold actual; split; exact hv.high _; exact zero_le_one
  long := by
    intro T hn
    apply hv.long
    intro h
    exact hn (by simp [actual,h])
  real := by
    intro T hn
    by_contra hx
    exact hn (ite_eq_right hx)

theorem actual_loop (p : α) (v : Finset α → ℝ) (c : Toss ι) :
    actual D p v (loop (D.run c) p) = v (loop (D.run c) p) := ite_eq_left ⟨c,rfl⟩

theorem variation (hv : Valid ρ δ J v) (p : α) (c : Toss ι) (B : Finset α) :
    oscill D (actual D p v) (loop (D.run c) p) B ≤
      |v (loop (D.run c) p) - v (loop (D.run c) p ∪ B)| := by
  let A := loop (D.run c) p
  change oscill D _ A B ≤ |v A - v (A ∪ B)|
  by_cases ht : admitted D (A ∪ B)
  swap
  · rw [oscill,flag_zero ht,mul_zero]
    exact abs_nonneg _
  obtain ⟨a,ha⟩ := ht
  have he : ∃ a, loop (D.run a) p = A ∪ B :=
    ⟨a,identify ha (mem_union_left _ (own _ _))⟩
  have hg : admitted D (A ∪ B) := ⟨a,ha⟩
  have hh : actual D p v A = v A := actual_loop D p v c
  rw [oscill,flag_one hg,mul_one,hh,actual,ite_eq_left he,← sq_abs,sq]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
  exact ⟨by linarith only [hv.low A,hv.high (A ∪ B)],by linarith only [hv.high A,hv.low (A ∪ B)]⟩

theorem motion_le (hv : Valid ρ δ J v) (p : α) : motion D (actual D p v) p ≤ J := by
  refine Weighted.eval_upper _ (fair ι).total fun c _ => ?_
  exact (sum_le_sum fun B _ => variation D hv p c B).trans (hv.step _ _ (listed _ _))

end Mott.Wind.Guard
