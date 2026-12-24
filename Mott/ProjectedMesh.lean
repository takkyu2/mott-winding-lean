module

public import Mott.Measurements

/-! # The artificial occupation tilt can be chosen after fixing the number of steps -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ}

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
open Filter

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
variable {s c D q : ℝ} {Q V : ℕ}

def penaltySize (m : ℕ) (β : ℝ) := 2*compareCost m β

theorem penaltySize_pos (m : ℕ) (β : ℝ) : 0 < penaltySize m β :=
  mul_pos zero_lt_two (compareCost_pos _ _)

theorem step_small (w : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, w / (n:ℝ) ≤ u := by
  obtain ⟨j,hj⟩ := exists_nat_gt (w/u)
  filter_upwards [eventually_ge_atTop (j+1)] with n hn
  have hn' : 0 < n := by omega
  have hh := (div_lt_iff₀ hu).mp hj
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact hh.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : j ≤ n)) hu.le)

theorem rootVol_upper (hL : 1 ≤ L) : rootVol L ≤ (L:ℝ)^2 := by
  rw [rootVol,Real.sqrt_le_iff]
  refine ⟨sq_nonneg _,?_⟩
  rw [Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast hL) (by norm_num)

namespace MeshSize
variable (T : MeshSize s r w m)
include T

theorem rate_le : r ≤ rateRadius w :=
  T.small.trans (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [T.upper])) (by norm_num))

theorem at_most_one : r ≤ 1 := by
  have h := Real.exp_le_one_iff.mpr (by norm_num : -((1024:ℝ)/8) - 3 ≤ 0)
  exact T.small.trans (by unfold strength rateRadius; linarith only [h])

theorem law (hL : 3 ≤ L) (hh : |h| ≤ 3/8) (n : ℕ) :
    MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) := by
  have hw := T.lower
  refine ⟨(site_card L).symm,div_pos (by linarith) (by positivity),?_,hh,
    cubic_positive T.pos.le,traffic_diag (by omega) _,fun x => ?_⟩
  · rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact le_trans (by linarith : (1:ℝ) ≤ w)
      (le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.succ_pos m))
  exact (cubicRates_sum T.pos.le x).trans (mul_le_of_le_one_right (by norm_num) T.at_most_one)

theorem project [NeZero L] (hL : 3 ≤ L)
    (hv : largeEnough m (beta s r) (rootVol L)) (n : ℕ) :
    ∃ h : ℝ, ∃ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (penaltySize m (beta s r) * (L:ℝ)^2) := by
  rw [T.length] at hv
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  obtain ⟨h,hh,_,hc⟩ := cubic_sectors hL hk T.pos.le T.rate_le T.lower hv n
  have hh' : |h| ≤ 3/8 := hh.trans (by norm_num)
  let P := T.law hL hh' n
  refine ⟨h,P,?_⟩
  rw [MeshLaw.Projected,T.length,penaltySize]
  have hx := P.histories_pos (le_refl (L^3))
  have hd := compareCost_pos m (((m+1:ℕ):ℝ)*w)
  refine le_trans (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← P.histories_sector,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rootVol_upper (by omega)) (by positivity)) hx.le

end MeshSize
end Mott
