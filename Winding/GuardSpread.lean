module

public import Winding.GuardFee

/-! # Spread and opportunity on an actual circuit with the guard -/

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

theorem spread_le (hv : Valid ρ δ J v) (hL : 0 < L) (hm : 0 ≤ M)
    (he : ∀ c, v (loop (D.run c) p) ≠ 0 →
      billAt D q p (loop (D.run c) p) ≤ M * powerAt D q p (loop (D.run c) p)) :
    spread D q (actual D p v) p L ≤ M := by
  refine Weighted.eval_upper _ (fair ι).total fun c _ => ?_
  rw [tax,actual_loop]
  let T := loop (D.run c) p
  by_cases hz : v T = 0
  · change v T ^ 2 * _ / _ ≤ M
    rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div]
    exact hm
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hL (power_nonneg D q p T))]
  have ht : (v T)^2 ≤ 1 := by nlinarith only [hv.low T,hv.high T]
  exact (mul_le_of_le_one_left (Detect.bill_nonneg D q p T) ht).trans ((he c hz).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL.le) hm))

def prime (ρ : α → ℝ) (δ a L : ℝ) (p : α) (v : Finset α → ℝ) (T : Finset α) :=
  v T = 1 ∧ 6*δ ≤ netCharge ρ T ∧ L ≤ a * powerAt D q p T

theorem event_le (E : Toss ι → Prop)
    (he : ∀ c, E c → prime D q ρ δ a L p v (loop (D.run c) p)) :
    (fair ι).law.event E ≤ opportunity D q ρ (actual D p v) p a (6*δ) L := by
  rw [Weighted.event_flag]
  refine Weighted.eval_mono _ fun c _ => ?_
  rw [Detect.potential,actual_loop]
  by_cases h : E c
  · have hh := he c h
    rw [flag_one h,flag_one hh.2,hh.1]
    norm_num
  rw [flag_zero h]
  exact mul_nonneg (sq_nonneg _) (flag_nonneg _)

end Mott.Wind.Guard
