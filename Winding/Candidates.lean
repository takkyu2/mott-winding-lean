module

public import Winding.Intensity

/-! # Taking the charge −1 objects whose support fits in one thermal length -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w f g : Ω → ℝ} {D E : Finset V} {R A B : Finset Ω}
  {p : Ω} {ρ : ℝ} {Q : Ω → ℤ}

def minuses (Q : Ω → ℤ) (b : ℝ) (D : Finset V) :=
  (F.objects D).filter fun p => Q p = -1 ∧ F.size p ≤ b

variable {b k : ℝ}

omit [DecidableEq Ω] in
theorem minus_charge (hp : p ∈ F.minuses Q b D) : Q p = -1 := (mem_filter.mp hp).2.1

omit [DecidableEq Ω] in
theorem minus_ne (p : Ω) (hp : p ∈ F.minuses Q b D) : Q p ≠ 0 := by
  rw [F.minus_charge hp]; decide

omit [DecidableEq Ω] in
theorem minus_le (Q : Ω → ℤ) (b : ℝ) (D : Finset V) (p : Ω) :
    |mark (F.minuses Q b D) p| ≤ amt Q p := by
  rw [abs_of_nonneg (mark_nonneg _ _)]
  by_cases hp : p ∈ F.minuses Q b D
  · exact (mark_le _ _).trans (unit_le (F.minus_ne _ hp))
  rw [mark,flag_zero hp]
  exact amt_nonneg _ _

omit [DecidableEq Ω] in
theorem minus_cover (hρ : 0 ≤ ρ) (Q : Ω → ℤ) (b : ℝ) (hp : p ∈ F.objects D) :
    amt Q p ≤ 2 * mark (F.minuses Q b D) p + (Q p : ℝ) + 2 * F.largeFee ρ b Q p := by
  have hn := F.largeFee_nonneg hρ b Q p
  have hm := mark_nonneg (F.minuses Q b D) p
  rcases le_or_gt 0 (Q p) with hi | hi
  · rw [amt,abs_of_nonneg (show 0 ≤ (Q p : ℝ) by exact_mod_cast hi)]
    linarith
  have hu := unit_le hi.ne
  by_cases hv : amt Q p ≤ 1 ∧ F.size p ≤ b
  · have hq : Q p = -1 := by
      have hc := hv.1
      rw [amt,abs_of_neg (show (Q p : ℝ) < 0 by exact_mod_cast hi)] at hc
      have h' : -Q p ≤ 1 := by exact_mod_cast hc
      omega
    have hx : p ∈ F.minuses Q b D := mem_filter.mpr ⟨hp,hq,hv.2⟩
    rw [mark,flag_one hx,hq,Int.cast_neg,Int.cast_one]
    linarith [hv.1]
  have h₁ : amt Q p ≤ F.largeFee ρ b Q p := by
    rw [largeFee,ite_eq_right hv,fee]
    exact le_mul_of_one_le_right (amt_nonneg _ _) (hu.trans (le_add_of_nonneg_right (by positivity)))
  have h₂ : -(Q p : ℝ) ≤ amt Q p := neg_le_abs _
  linarith

theorem mean_minuses (hw : ∀ p, 0 ≤ w p) (hρ : 0 ≤ ρ)
    (hz : F.mean w (fun p => (Q p : ℝ)) D = 0)
    (ht : F.mean w (F.largeFee ρ b Q) D ≤ F.mean w (amt Q) D / 4) :
    F.mean w (amt Q) D ≤ 4 * F.mean w (mark (F.minuses Q b D)) D := by
  have h := F.mean_le_mean hw (g := fun p => 2 * mark (F.minuses Q b D) p +
    (Q p : ℝ) + 2 * F.largeFee ρ b Q p) (fun _ => F.minus_cover hρ Q b)
  rw [mean_additive, mean_additive, mean_scaled, mean_scaled,hz] at h
  linarith

theorem mean_fee_le (hw : ∀ p, 0 ≤ w p)
    (hs : ∀ p, F.size p ≤ b → ρ * (F.ban p).card ≤ 144)
    (ht : F.mean w (F.largeFee ρ b Q) D ≤ F.mean w (amt Q) D / 4)
    (ha : 0 ≤ F.mean w (amt Q) D) :
    F.mean w (F.fee ρ Q) D ≤ 146 * F.mean w (amt Q) D := by
  have h : F.mean w (F.fee ρ Q) D ≤ F.mean w (fun p =>
      145 * amt Q p + F.largeFee ρ b Q p) D := by
    refine F.mean_le_mean hw fun p _ => ?_
    unfold largeFee
    split
    next hi =>
      rw [add_zero,fee,mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [hi.1,hs p hi.2]) (amt_nonneg _ _)
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (amt_nonneg _ _))
  rw [mean_additive,mean_scaled] at h
  linarith

theorem fee_neutral (hw : ∀ p, 0 ≤ w p) (hk : 0 < k)
    (hs : F.Small w (fun p => k * (Q p : ℝ))) (D : Finset V) :
    F.partition w D ≤ Real.exp (F.mean w (F.fee k⁻¹ Q) D) * F.coeff w Q D 0 := by
  let R := (F.objects D).filter fun p => Q p ≠ 0
  have hr : ∀ p ∈ R, Q p ≠ 0 := fun _ hp => (mem_filter.mp hp).2
  have hc := F.scaled_budget hk hw hs (filter_subset _ _ : R ⊆ F.objects D) hr
  refine F.partition_from_erase (R := R) hw (fun p hp hn => by
    by_contra hm; exact hn (mem_filter.mpr ⟨hp,hm⟩)) (F.erase_cost hw hc ?_)
  intro p _
  by_cases hp : p ∈ R
  · rw [mark,flag_one hp,ite_eq_left hp,fee]
    have h₁ := unit_le (hr p hp)
    exact (add_le_add_left h₁ _).trans (le_mul_of_one_le_left
      (add_nonneg (amt_nonneg _ _) (by positivity)) h₁)
  rw [mark,flag_zero hp,ite_eq_right hp,add_zero]
  exact F.fee_nonneg (inv_nonneg.mpr hk.le) _ _

end Mott.Catalogue
