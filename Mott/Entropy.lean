module

public import Mott.Reveal

/-! # The fourth-power inequality for different acceptance sets -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]


namespace Reading
variable {J : Type} [Fintype ι] (C : Coins ι) (R : Reading ι J)
  {S : Finset ι} {i : ι} {j : J} {x y : Toss ι}


variable {W : J → Toss ι → ℝ}

theorem marginal (hj : j ∈ R.pins) : C.law.eval R.good ≤ C.law.event (R.accept j) :=
  C.law.event_mono (A := R.success) fun _ _ h => h j hj

theorem initial_info :
    R.info C univ R.initialCredit =
      (-((R.pins.card : ℝ) - 4) * Real.log (C.law.eval R.good)) * C.law.eval R.good := by
  rw [info,← Weighted.eval_mul]
  refine C.law.eval_congr fun x _ => ?_
  by_cases hx : R.success x
  · have he (j) (hj : j ∈ R.pins) : Real.log (R.initialCredit j x) = 0 := by
      rw [initialCredit,flag_one (hx j hj),Real.log_one]
    rw [R.good_one hx,sum_eq_zero he,C.avg_all]; ring
  rw [R.good_zero hx,zero_mul,mul_zero]

theorem final_info (W : J → Toss ι → ℝ) :
    R.info C ∅ W =
      ∑ j ∈ R.pins, C.law.eval (fun x => R.good x * Real.log (W j x)) := by
  rw [info,← C.law.eval_sum R.pins (fun j x => R.good x * Real.log (W j x))]
  refine C.law.eval_congr fun x _ => ?_
  rw [← mul_sum,C.avg_empty]
  by_cases hx : R.success x
  · rw [R.good_one hx,Real.log_one,mul_zero,sub_zero]
  rw [R.good_zero hx,zero_mul,zero_mul]

theorem log_cap (hc : R.Credit C ∅ W) (hj : j ∈ R.pins)
    (hμ : 0 < C.law.eval R.good) :
    C.law.eval (fun x => R.good x * Real.log (W j x)) ≤
      (Real.log (C.law.event (R.accept j)) - Real.log (C.law.eval R.good)) *
        C.law.eval R.good := by
  let μ := C.law.eval R.good
  let p := C.law.event (R.accept j)
  let q := p / μ
  have hp : 0 < p := lt_of_lt_of_le hμ (R.marginal C hj)
  have hq : 0 < q := div_pos hp hμ
  calc
    _ ≤ C.law.eval (fun x => (Real.log q - 1) * R.good x + q⁻¹ * W j x) := by
        refine C.law.eval_mono fun x _ => ?_
        by_cases hx : R.success x
        · rw [R.good_one hx,one_mul,mul_one,← div_eq_inv_mul]
          have hw := hc.pos j hj x hx
          have he := Real.log_le_sub_one_of_pos (div_pos hw hq)
          rw [Real.log_div hw.ne' hq.ne'] at he
          linarith
        rw [R.good_zero hx,zero_mul,mul_zero,zero_add]
        exact mul_nonneg (inv_pos.mpr hq).le (hc.nn j hj x)
    _ ≤ (Real.log q - 1) * μ + q⁻¹ * p := by
        rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc.budget j hj) (inv_pos.mpr hq).le)
    _ = _ := by
        have he : q⁻¹ * p = μ := by rw [show q = p / μ from rfl,inv_div,div_mul_cancel₀ _ hp.ne']
        rw [he,show q = p / μ from rfl,Real.log_div hp.ne' hμ.ne']
        dsimp only [μ,p]; ring

theorem log_fourth (hμ : 0 < C.law.eval R.good) :
    4 * Real.log (C.law.eval R.good) ≤ ∑ j ∈ R.pins, Real.log (C.law.event (R.accept j)) := by
  obtain ⟨W,hc,hi⟩ := R.reveal C _ (R.initial_credit C)
  rw [R.initial_info,R.final_info] at hi
  have hb := hi.trans (sum_le_sum fun j hj => R.log_cap C hc hj hμ)
  rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul] at hb
  have he := (mul_le_mul_iff_left₀ hμ).mp hb
  linarith

theorem fourth :
    C.law.event R.success ^ 4 ≤ ∏ j ∈ R.pins, C.law.event (R.accept j) := by
  change C.law.eval R.good ^ 4 ≤ _
  rcases (C.law.eval_nonneg (f := R.good) (fun x _ => R.good_nonneg x)).eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 4 ≠ 0)]
    exact prod_nonneg fun _ _ => C.law.event_nonneg _
  have hp (j) (hj : j ∈ R.pins) : 0 < C.law.event (R.accept j) :=
    lt_of_lt_of_le h (R.marginal C hj)
  rw [← Real.log_le_log_iff (pow_pos h 4) (prod_pos hp),Real.log_pow,
    Real.log_prod (fun j hj => (hp j hj).ne')]
  norm_num only [Nat.cast_ofNat]
  exact R.log_fourth C h

end Reading
end Mott
