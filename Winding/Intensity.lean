module

public import Winding.Neutral

/-! # Variance on the scale of the mean absolute charge

The support of a whole connected component need not be bounded. The
factor ρ in the cost of deleting its neighbourhood is crucial.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w f g : Ω → ℝ} {D E : Finset V} {R A B : Finset Ω}
  {p : Ω} {ρ : ℝ} {Q : Ω → ℤ}

def amt (Q : Ω → ℤ) (p : Ω) : ℝ := |(Q p : ℝ)|

def fee (ρ : ℝ) (Q : Ω → ℤ) (p : Ω) :=
  amt Q p * (amt Q p + ρ * (F.ban p).card)

def largeFee (ρ b : ℝ) (Q : Ω → ℤ) (p : Ω) :=
  if amt Q p ≤ 1 ∧ F.size p ≤ b then 0 else F.fee ρ Q p

omit [DecidableEq V] [DecidableEq Ω] [Fintype Ω] in
theorem unit_le (hp : Q p ≠ 0) : 1 ≤ amt Q p := by
  rw [amt,← Int.cast_abs]
  exact_mod_cast (show (1:ℤ) ≤ |Q p| from Int.add_one_le_iff.mpr (abs_pos.mpr hp))

omit [DecidableEq V] [DecidableEq Ω] [Fintype Ω] in
theorem amt_nonneg (Q : Ω → ℤ) (p : Ω) : 0 ≤ amt Q p := abs_nonneg _

omit [DecidableEq Ω] [Fintype Ω] in
theorem fee_nonneg (hρ : 0 ≤ ρ) (Q : Ω → ℤ) (p : Ω) : 0 ≤ F.fee ρ Q p :=
  mul_nonneg (amt_nonneg _ _) (add_nonneg (amt_nonneg _ _) (by positivity))

omit [DecidableEq Ω] [Fintype Ω] in
theorem largeFee_nonneg (hρ : 0 ≤ ρ) (b : ℝ) (Q : Ω → ℤ) (p : Ω) :
    0 ≤ F.largeFee ρ b Q p := by
  unfold largeFee
  split
  · exact le_rfl
  exact F.fee_nonneg hρ _ _

theorem mean_le_mean (hw : ∀ p, 0 ≤ w p) (hl : ∀ p ∈ F.objects D, f p ≤ g p) :
    F.mean w f D ≤ F.mean w g D := by
  apply le_of_mul_le_mul_left _ (F.partition_pos hw D)
  rw [F.mean_formula hw,F.mean_formula hw]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hl p hp)
    (mul_nonneg (hw p) (F.partition_pos hw _).le)

theorem mean_le_raw (hw : ∀ p, 0 ≤ w p) (hf : ∀ p, 0 ≤ f p) (D : Finset V) :
    F.mean w f D ≤ ∑ p ∈ F.objects D, w p * f p := by
  apply le_of_mul_le_mul_left _ (F.partition_pos hw D)
  rw [F.mean_formula hw,mul_sum]
  exact sum_le_sum fun p _ => by
    rw [mul_comm (w p),mul_assoc]
    exact mul_le_mul_of_nonneg_right (F.partition_mono hw sdiff_subset) (mul_nonneg (hw p) (hf p))

theorem mean_scaled (w f : Ω → ℝ) (D : Finset V) (k : ℝ) :
    F.mean w (fun p => k * f p) D = k * F.mean w f D := by
  simp only [mean, ← mul_sum, massOn_mul,mul_div_assoc]

theorem mean_additive (w f g : Ω → ℝ) (D : Finset V) :
    F.mean w (fun p => f p + g p) D = F.mean w f D + F.mean w g D := by
  simp only [mean,sum_add_distrib,massOn_add,add_div]

omit [DecidableEq Ω] in
theorem scaled_hits {k : ℝ} (hk : 0 < k) (hw : ∀ p, 0 ≤ w p)
    (hs : F.Small w (fun p => k * (Q p : ℝ))) (D : Finset V) (x : V) :
    ∑ p ∈ F.hits D x, w p * amt Q p ≤ k⁻¹ := by
  apply le_of_mul_le_mul_left _ hk
  rw [mul_inv_cancel₀ hk.ne',mul_sum]
  refine le_trans (sum_le_sum fun p _ => ?_) (F.small_cost hw hs D x)
  rw [mul_left_comm,cost,abs_mul,abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hw p)

omit [DecidableEq Ω] in
theorem scaled_budget {k : ℝ} (hk : 0 < k) (hw : ∀ p, 0 ≤ w p)
    (hs : F.Small w (fun p => k * (Q p : ℝ))) (hr : R ⊆ F.objects D)
    (hc : ∀ p ∈ R, Q p ≠ 0) : F.LocalBudget w D R k⁻¹ := by
  refine ⟨hr, fun x => le_trans ?_ (F.scaled_hits hk hw hs D x)⟩
  refine (sum_le_sum (g := fun p => w p * amt Q p) fun p hp =>
    le_mul_of_one_le_right (hw p) (unit_le (hc p (mem_filter.mp hp).1))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hr) fun _ _ _ =>
    mul_nonneg (hw _) (amt_nonneg _ _)

theorem shift_scaled {k : ℝ} (hk : 0 < k) (hw : ∀ p, 0 ≤ w p)
    (hs : F.Small w (fun p => k * f p)) (D : Finset V) (p : Ω) :
    |F.mean w f (D \ F.ban p) - F.mean w f D| ≤ k⁻¹ * (F.ban p).card := by
  have he : D \ (D \ F.ban p) ⊆ F.ban p := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    by_contra hv
    exact hn (mem_sdiff.mpr ⟨hy,hv⟩)
  have hi := F.mean_shift (D := D) (E := D \ F.ban p) hw hs sdiff_subset
  rw [mean_scaled,mean_scaled,← mul_sub,abs_mul,abs_of_pos hk,abs_sub_comm] at hi
  exact (le_inv_mul_iff₀ hk).mpr (hi.trans (Nat.cast_le.mpr (card_le_card he)))

theorem variance_fee {k : ℝ} (hk : 0 < k) (hw : ∀ p, 0 ≤ w p)
    (hs : F.Small w (fun p => k * f p)) (hf : ∀ p, |f p| ≤ amt Q p) (D : Finset V) :
    F.massOn w D (fun A => ((∑ p ∈ A, f p) - F.mean w f D)^2) ≤
      F.mean w (F.fee k⁻¹ Q) D * F.partition w D := by
  rw [F.second_centered hw, mul_comm, F.mean_formula hw]
  refine sum_le_sum fun p _ => ?_
  let u := F.mean w f (D \ F.ban p) - F.mean w f D
  have h := (abs_add_le (f p) u).trans (add_le_add (hf p) (F.shift_scaled hk hw hs D p))
  have hi : f p * (f p + u) ≤ F.fee k⁻¹ Q p := (le_abs_self (f p * (f p + u))).trans (by
    rw [abs_mul]
    exact mul_le_mul (hf p) h (abs_nonneg _) (amt_nonneg _ _))
  exact le_trans (le_of_eq (by ring : w p * (f p * (F.partition w (D \ F.ban p) *
    (f p + u))) = w p * F.partition w (D \ F.ban p) * (f p * (f p + u))))
    (mul_le_mul_of_nonneg_left hi (mul_nonneg (hw p) (F.partition_pos hw _).le))

end Mott.Catalogue
