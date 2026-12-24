module

public import Winding.Tail

/-! # Canonical projection with a numerical constant, independent of temperature -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h : ℝ} {G : Vicinity S}

open Catalogue

theorem Dilute.intensity_lower (H : Dilute G K n m B t) (hk : 2 ≤ K) (hh : |h| ≤ 1/8) :
    Fintype.card S * Real.exp (-elapsed n m t * (17/32 - |h|)) ≤
      (catalog G K n m).mean (closedW B h t) (amt excess) univ := by
  obtain ⟨k,hk',he⟩ : ∃ k : Fin (K+1), k.val ≠ 1 ∧ atom h k.val + 1/32 = 17/32 - |h| := by
    rcases le_total h 0 with h₁ | h₁
    · refine ⟨⟨0,by omega⟩,by simp,?_⟩
      rw [abs_of_nonpos h₁]; norm_num [atom]; ring
    refine ⟨⟨2,by omega⟩,by simp,?_⟩
    rw [abs_of_nonneg h₁]; norm_num [atom]; ring
  rw [← he]
  refine (H.mean_defects hk' (show |h| ≤ 3/8 by linarith)).trans
    (Catalogue.mean_le_mean _ (H.nonneg _) fun p _ => ?_)
  by_cases hp : p ∈ defects n m k
  · refine (mark_le _ _).trans (unit_le ?_)
    rw [defect_charge hp]
    omega
  rw [Catalogue.mark,flag_zero hp]
  exact amt_nonneg _ _

theorem Dilute.intensity_upper (H : Dilute G K n m B t) (hh : |h| ≤ 1/8) :
    (catalog G K n m).mean (closedW B h t) (amt excess) univ ≤ Fintype.card S := by
  let F := catalog G K n m
  have hb : 0 < elapsed n m t / 16 := by linarith [H.beta]
  have hs := H.scaled_small hh (fun p => (excess p : ℝ)) (fun _ => le_rfl)
  have ht := F.objects_sum (fun p => mul_nonneg (H.nonneg h p) (amt_nonneg excess p))
    (F.scaled_hits hb (H.nonneg _) hs univ)
  refine (F.mean_le_raw (H.nonneg _) (amt_nonneg _) _).trans (ht.trans ?_)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_inv_le_iff₀ hb,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [H.low,Nat.cast_nonneg (α := ℝ) (m+1)])
    (Nat.cast_nonneg _)

theorem Dilute.large_fee_sum (H : Dilute G K n m B t) (hh : |h| ≤ 1/8) :
    let b := elapsed n m t
    let F := catalog G K n m
    F.mean (closedW B h t) (F.largeFee (b/16)⁻¹ b excess) univ ≤
      Fintype.card S * Real.exp (-b * (17/32 - |h|)) / 4 := by
  let b := elapsed n m t
  let F := catalog G K n m
  let T := F.largeFee (b/16)⁻¹ b excess
  let e := Real.exp (-b * (9/16-|h|))
  have hb : 512 ≤ b := H.beta
  have ht : ∀ p, 0 ≤ T p := F.largeFee_nonneg (by positivity) _ _
  have he : 0 < e := Real.exp_pos _
  have hit (x : Cell S m) :
      ∑ p ∈ F.hits univ x, closedW B h t p * T p ≤ e/4 := by
    refine le_trans (sum_le_sum fun p _ => H.large_fee_point hh p) ?_
    rw [← mul_sum,sum_add_distrib]
    have hn := F.light_hits H.hood (H.small (-3/8) (by norm_num)) univ x
    have hp := F.light_hits H.hood (H.small (3/8) (by norm_num)) univ x
    refine (mul_le_mul_of_nonneg_left (add_le_add hn hp)
      (by positivity : 0 ≤ 10 * e)).trans ?_
    linarith
  refine (F.mean_le_raw (H.nonneg _) ht univ).trans
    ((F.objects_sum (fun p => mul_nonneg (H.nonneg h p) (ht p)) hit).trans ?_)
  have hm : ((m+1:ℕ):ℝ) ≤ Real.exp (b/32) := by
    have hl : 512 * ((m+1:ℕ):ℝ) ≤ b := H.low
    linarith [Real.add_one_le_exp (b/32)]
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  calc
    _ ≤ Real.exp (b/32) * (Fintype.card S : ℝ) * (e / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
        (by positivity)
    _ = _ := by
      have h₁ : Real.exp (b/32) * e = Real.exp (-b * (17/32-|h|)) := by
        unfold e
        rw [← Real.exp_add]
        congr 1; ring
      rw [← h₁]
      ring

theorem Dilute.uniform_comparison (H : Dilute G K n m B t) (hk : 2 ≤ K)
    {v : ℝ} (hv : 1 ≤ v) (hv' : v^2 = Fintype.card S) :
    ∃ h : ℝ, |h| ≤ 1/8 ∧
      (∀ q : ℤ, (catalog G K n m).coeff (closedW B h t) excess univ q ≤
        comparison * (catalog G K n m).coeff (closedW B h t) excess univ 0) ∧
      (catalog G K n m).partition (closedW B h t) univ ≤
        comparison * v * (catalog G K n m).coeff (closedW B h t) excess univ 0 := by
  obtain ⟨h,hh,hz⟩ := H.center hk
  have ha := H.intensity_lower hk hh
  have ht := (H.large_fee_sum hh).trans (div_le_div_of_nonneg_right ha
    (by norm_num : (0:ℝ) ≤ 4))
  exact ⟨h,hh,Catalogue.intensity_comparison _ (H.nonneg _)
    (by linarith [H.beta] : 0 < elapsed n m t / 16) (H.scaled_small hh) hz
    H.short_support ht (le_trans (by positivity) ha) hv ((H.intensity_upper hh).trans_eq hv'.symm)⟩

theorem Dilute.uniform_sectors (H : Dilute G K n m B t) (hk : 2 ≤ K)
    (hs : Supported G B) {v : ℝ} (hv : 1 ≤ v) (hv' : v^2 = Fintype.card S) :
    ∃ h : ℝ, |h| ≤ 1/8 ∧
      (∀ q : ℤ, sector K n m B h t q ≤ comparison * sector K n m B h t 0) ∧
      (catalog G K n m).partition (closedW B h t) univ ≤ comparison * v * sector K n m B h t 0 := by
  obtain ⟨h,hh,hq,hz⟩ := H.uniform_comparison hk hv hv'
  exact ⟨h,hh,fun q => by rw [sector_coeff hs H.diag,sector_coeff hs H.diag]; exact hq q,
    by rw [sector_coeff hs H.diag]; exact hz⟩

end Mott
