module

public import Mott.DegreeWeight

/-! # A uniform second-order intensity and a third-order tail for connected films -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}

abbrev particles (L K n m : ℕ) [NeZero K] := catalog (cubicGraph L) K n m

def localRate (r w h : ℝ) (z : Film (Site L) K n m) :=
  closedW (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) z

def strength := rateRadius 1024

theorem strength_pos : 0 < strength := rateRadius_pos _

structure Thin (L : ℕ) (r w h : ℝ) : Prop where
  large : 3 ≤ L
  positive : 0 ≤ r
  small : r ≤ strength
  lower : 512 ≤ w
  upper : w ≤ 1024
  center : |h| ≤ 3/8

namespace Thin

variable (H : Thin L r w h)
include H

theorem ratio : 0 ≤ r / strength ∧ r / strength ≤ 1 :=
  ⟨div_nonneg H.positive strength_pos.le,div_le_one_of_le₀ H.small strength_pos.le⟩

omit [NeZero K] in
theorem nonneg (z : Film (Site L) K n m) : 0 ≤ localRate r w h z :=
  closedW_nonneg (cubic_positive H.positive) (div_nonneg (by linarith [H.lower]) (by positivity)) _

theorem light : (particles L K n m).Light (localRate strength w h) := by
  have hR : strength ≤ rateRadius w := by
    unfold strength rateRadius
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [H.upper])) (by norm_num)
  have ht := tilt_light (K := K) (n := n) (m := m) (a := 0) H.large strength_pos.le hR
    H.lower H.center 0 (by norm_num)
  rw [tilted_zero] at ht
  exact ht

omit [NeZero K] in
theorem scale (z : Film (Site L) K n m) {k : ℕ} (hk : k ≤ (moving z).card) :
    localRate r w h z ≤ (r/strength)^k * localRate strength w h z :=
  film_scaled_le (by linarith [H.large]) strength_pos H.positive H.small
    (div_nonneg (by linarith [H.lower]) (by positivity)) h z hk

theorem hits (D : Finset (Cell (Site L) m)) (x : Cell (Site L) m)
    (T : Finset (Film (Site L) K n m))
    (ht : T ⊆ (particles L K n m).hits D x) {k d : ℕ}
    (hT : ∀ z ∈ T, localRate r w h z ≠ 0 → k ≤ (moving z).card ∧ d ≤ (support z).card) :
    ∑ z ∈ T, localRate r w h z * Real.exp (support z).card ≤
      (r / strength)^k * Real.exp (-(d:ℝ)) / 2048 := by
  let F := particles L K n m
  have hR : Thin L strength w h :=
    ⟨H.large,strength_pos.le,le_rfl,H.lower,H.upper,H.center⟩
  let c := (r/strength)^k * Real.exp (-(d:ℝ))
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg H.ratio.1 _) (Real.exp_pos _).le
  have hn (z) : 0 ≤ F.reserve (localRate strength w h) z :=
    mul_nonneg (hR.nonneg z) (Real.exp_pos _).le
  calc
    _ ≤ ∑ z ∈ T, c * F.reserve (localRate strength w h) z := by
      refine sum_le_sum fun z hz => ?_
      by_cases he : localRate r w h z = 0
      · rw [he,zero_mul]; exact mul_nonneg hc (hn _)
      obtain ⟨hk,hd⟩ := hT z hz he
      have he' : (support z).card ≤ -(d:ℝ) + 2*F.size z := by
        change ((support z).card:ℝ) ≤ -(d:ℝ) + 2*((support z).card:ℝ)
        linarith [Nat.cast_le (α := ℝ) |>.mpr hd]
      refine (mul_le_mul (H.scale z hk) (Real.exp_le_exp.mpr he') (Real.exp_pos _).le
        (mul_nonneg (pow_nonneg H.ratio.1 _) (hR.nonneg z))).trans_eq ?_
      rw [Real.exp_add]
      unfold c Catalogue.reserve
      ring
    _ = c * ∑ z ∈ T, F.reserve (localRate strength w h) z := (mul_sum _ _ _).symm
    _ ≤ c * (1/2048) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg ht (fun z _ _ => hn z)).trans
        (F.light_hits cylinder_card H.light D x)) hc
    _ = _ := by rw [← mul_div_assoc,mul_one]

def rare (d : ℕ) (z : Film (Site L) K n m) : Prop :=
  (moving z).card ≠ 2 ∨ d ≤ (support z).card

def intensity (m : ℕ) (r : ℝ) :=
  (Real.exp (-((m+1:ℕ):ℝ)) + (r/strength)^2) / 2048

def residual (m d : ℕ) (r : ℝ) :=
  (Real.exp (-((m+1:ℕ):ℝ)) + (r/strength)^3 + (r/strength)^2 * Real.exp (-(d:ℝ))) / 2048

theorem zero (D : Finset (Cell (Site L) m)) (x : Cell (Site L) m)
    (T : Finset (Film (Site L) K n m))
    (ht : T ⊆ (particles L K n m).hits D x) :
    ∑ z ∈ T with moving z = ∅, localRate r w h z * Real.exp (support z).card ≤
      Real.exp (-((m+1:ℕ):ℝ)) / 2048 := by
  rw [← one_mul (Real.exp _),← pow_zero (r/strength)]
  apply H.hits D x _ ((filter_subset _ _).trans ht)
  intro z hz he
  have hh := (Catalogue.mem_hits _).mp (ht (mem_filter.mp hz).1)
  exact ⟨Nat.zero_le _,stationary_size (closed_of_ne he) (mem_filter.mp hz).2 ⟨x,hh.2⟩⟩

theorem dilute (D : Finset (Cell (Site L) m)) (x : Cell (Site L) m) :
    ∑ z ∈ (particles L K n m).hits D x, localRate r w h z * Real.exp (support z).card ≤
      intensity m r := by
  let T := (particles L K n m).hits D x
  rw [← sum_filter_add_sum_filter_not T (fun z => moving z = ∅),intensity,add_div]
  refine add_le_add (H.zero D x T Subset.rfl) ?_
  simpa only [Nat.cast_zero,neg_zero,Real.exp_zero,mul_one] using
    H.hits D x (T.filter fun z => ¬moving z = ∅) (filter_subset _ _) (k := 2) (d := 0)
      (fun z hz he => ⟨by
        have h₁ := no_single (closed_of_ne he)
        have h₂ := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_filter.mp hz).2)
        omega,Nat.zero_le _⟩)

theorem exceptional (D : Finset (Cell (Site L) m)) (x : Cell (Site L) m) (d : ℕ) :
    ∑ z ∈ (particles L K n m).hits D x with rare d z,
      localRate r w h z * Real.exp (support z).card ≤ residual m d r := by
  let T := ((particles L K n m).hits D x).filter (rare d)
  have ht : T ⊆ (particles L K n m).hits D x := filter_subset _ _
  let U := T.filter fun z => ¬moving z = ∅
  have hu : U ⊆ T := filter_subset _ _
  rw [← sum_filter_add_sum_filter_not T (fun z => moving z = ∅),
    ← sum_filter_add_sum_filter_not U (fun z => 3 ≤ (moving z).card),
    residual,add_div,add_div,add_assoc]
  refine add_le_add (H.zero D x T ht) (add_le_add ?_ ?_)
  · simpa only [Nat.cast_zero,neg_zero,Real.exp_zero,mul_one] using
      H.hits D x (U.filter fun z => 3 ≤ (moving z).card)
        ((filter_subset _ _).trans (hu.trans ht)) (k := 3) (d := 0)
        (fun _ hz _ => ⟨(mem_filter.mp hz).2,Nat.zero_le _⟩)
  apply H.hits D x _ ((filter_subset _ _).trans (hu.trans ht))
  intro z hz he
  obtain ⟨hu',hk⟩ := mem_filter.mp hz
  obtain ⟨ht',hn⟩ := mem_filter.mp hu'
  have hh : rare d z := (mem_filter.mp ht').2
  have h₁ := no_single (closed_of_ne he)
  have h₂ := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  unfold rare at hh
  omega

end Thin
end Mott
