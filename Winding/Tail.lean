module

public import Winding.Compare

/-! # Uniform control of the large and multiply charged components -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h : ℝ} {G : Vicinity S}

namespace Catalogue

theorem exponential_fee {x y u b ρ d : ℝ}
    (hx : 1 ≤ x) (hy : 0 ≤ y) (hu : u ≤ 1/8) (hb : 512 ≤ b)
    (hρ : ρ ≤ 1) (hd : 0 ≤ d) (he : d ≤ y * 9)
    (hc : 2 ≤ x ∨ b < y) :
    x * (x + ρ * d) ≤
      10 * Real.exp (-b * (9/16-u)) * Real.exp (b * (3/8-u) * x) * Real.exp (2*y) := by
  have hx' : 0 ≤ x := by linarith
  calc
    _ ≤ x * (10 * Real.exp (y+x)) := by
      apply mul_le_mul_of_nonneg_left _ hx'
      linarith [Real.add_one_le_exp (y+x),mul_le_of_le_one_left hd hρ]
    _ ≤ Real.exp x * (10 * Real.exp (y+x)) := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm,← Real.exp_add,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have h₁ : 2 ≤ b * (3 / 8 - u) := by nlinarith
      rcases hc with hc | hc
      · linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ b by linarith),
          mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hc)]
      linarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hx)]

omit [DecidableEq S] [Fintype S] in
theorem amt_strict {Ω : Type} {Q : Ω → ℤ} {p : Ω} (h : 1 < amt Q p) :
    2 ≤ amt Q p := by
  rw [amt,← Int.cast_abs] at *
  have hh : 1 < |Q p| := by exact_mod_cast h
  exact_mod_cast (show 2 ≤ |Q p| by omega)

end Catalogue

open Catalogue

theorem Dilute.edges (H : Dilute G K n m B t) (h : ℝ) (p : Film S K n m) :
    closedW B h t p * Real.exp (elapsed n m t * (3/8 - |h|) * amt excess p) ≤
      closedW B (-3/8) t p + closedW B (3/8) t p := by
  have hb : 0 ≤ elapsed n m t := by linarith [H.beta]
  rcases le_total (excess p : ℝ) 0 with hq|hq
  · refine le_trans ?_ (le_add_of_nonneg_right (H.nonneg _ _))
    rw [closed_shift B h (-3/8),amt,abs_of_nonpos hq,mul_neg,← neg_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (H.nonneg _ _)
    refine mul_le_mul_of_nonpos_right ?_ hq
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [neg_le_abs h]) hb
  refine le_trans ?_ (le_add_of_nonneg_left (H.nonneg _ _))
  rw [closed_shift B h (3/8),amt,abs_of_nonneg hq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [le_abs_self h]) hb) hq)) (H.nonneg _ _)

theorem Dilute.scaled_small (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
    (f : Film S K n m → ℝ) (hf : ∀ p, |f p| ≤ amt excess p) :
    (catalog G K n m).Small (closedW B h t) (fun p => elapsed n m t / 16 * f p) := by
  refine Catalogue.small_pair _ H.hood (H.nonneg _)
    (H.small (-3/8) (by norm_num)) (H.small (3/8) (by norm_num)) fun p => ?_
  refine le_trans ?_ (H.edges h p)
  have hb : 0 ≤ elapsed n m t := by linarith [H.beta]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ elapsed n m t / 16),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul (by nlinarith) (hf p) (abs_nonneg _) (by nlinarith))) (H.nonneg _ _)

theorem Dilute.short_support (H : Dilute G K n m B t) (p : Film S K n m)
    (hp : (catalog G K n m).size p ≤ elapsed n m t) :
    (elapsed n m t / 16)⁻¹ * ((catalog G K n m).ban p).card ≤ 144 := by
  have hb := H.beta
  rw [inv_mul_le_iff₀ (by linarith : 0 < elapsed n m t / 16)]
  linarith [(catalog G K n m).ban_bound H.hood p]

theorem Dilute.large_fee_point (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
    (p : Film S K n m) :
    let b := elapsed n m t
    let F := catalog G K n m
    closedW B h t p * F.largeFee (b/16)⁻¹ b excess p ≤
      (10 * Real.exp (-b * (9/16-|h|))) *
        (F.reserve (closedW B (-3/8) t) p + F.reserve (closedW B (3/8) t) p) := by
  let b := elapsed n m t
  let F := catalog G K n m
  have hb : 512 ≤ b := H.beta
  have hn : 0 ≤ (10 * Real.exp (-b * (9/16-|h|))) *
       (F.reserve (closedW B (-3/8) t) p + F.reserve (closedW B (3/8) t) p) := by
    unfold reserve
    have := H.nonneg (-3/8) p
    have := H.nonneg (3/8) p
    positivity
  dsimp only
  unfold largeFee
  split
  · rw [mul_zero]; exact hn
  next hi =>
    by_cases hq : excess p = 0
    · simp only [fee,amt,hq,Int.cast_zero,abs_zero,zero_mul,mul_zero]
      exact hn
    have hc : 2 ≤ amt excess p ∨ b < F.size p := by
      rcases lt_or_ge b (F.size p) with hy | hy
      · exact .inr hy
      exact .inl (amt_strict (lt_of_not_ge fun hv => hi ⟨hv,hy⟩))
    have hd := Catalogue.exponential_fee (unit_le hq) (F.size_nonneg p) hh hb
      (inv_le_one_of_one_le₀ (by linarith : 1 ≤ b/16)) (Nat.cast_nonneg _)
      (F.ban_bound H.hood p) hc
    refine (mul_le_mul_of_nonneg_left hd (H.nonneg h p)).trans ?_
    unfold reserve
    rw [← add_mul]
    have he := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (H.edges h p) (Real.exp_pos (2 * F.size p)).le)
      (by positivity : 0 ≤ 10 * Real.exp (-b * (9/16-|h|)))
    exact le_trans (le_of_eq (by dsimp [F,b]; ring)) he

end Mott
