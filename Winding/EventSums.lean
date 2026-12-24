module

public import Winding.Opposed
public import Winding.TailWeight

/-! # Event probabilities and unnormalized event moments on Sample L -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C K b q : ℝ}

theorem within_sum (hl : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) :
    HasSum (fun z : Sample L => density r B z * withinCycle i z) (I L r B i) := by
  rw [weighted_eq (r := r) (B := B) (f := withinCycle i) (g := fun z => selfTerm i z.2)
      (fun z hz => sum_congr rfl (fun C hc => congrArg (· ^ 2) (quotient_turns hl i z hz C hc)))]
  exact (integrable_self L hr hb i).expectation

theorem joint_sum (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) :
    HasSum (fun z : Sample L => density r B z * (winding z.2.2.2 i : ℝ)^2)
      (I L r B i + J L r B i) := by
  have h := ((integrable_self L hr hb i).expectation).add
    ((integrable_cross L hr hb i).expectation)
  simpa only [← mul_add,square_split,I,J] using h

theorem nonneutral_sum (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hh : ∀ i, I L r B i + J L r B i ≤ C * Real.exp (-(L:ℝ))) :
    ∃ p : ℝ, HasSum (fun z : Sample L => if neutral z then 0 else density r B z) p ∧
      p ≤ 3*C*Real.exp (-(L:ℝ)) := by
  have hs : Summable fun z : Sample L => if neutral z then 0 else density r B z := by
    refine Summable.of_nonneg_of_le ?_ ?_ (probability L hr hb).summable
    · intro z; split <;> first | exact le_rfl | exact mass_nonneg hr hb _
    intro z; split <;> first | exact le_rfl | exact mass_nonneg hr hb _
  have ht := hasSum_sum (s := univ) (fun i _ => joint_sum (L := L) hr hb i)
  refine ⟨_,hs.hasSum,le_trans (hasSum_le (fun z => ?_) hs.hasSum ht) ?_⟩
  · simpa only [mul_ite,mul_zero,mul_one,mul_sum] using
      mul_le_mul_of_nonneg_left (outside_le z)
        (show 0 ≤ density r B z from mass_nonneg hr hb _)
  refine (sum_le_sum (s := univ) fun i _ => hh i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

variable {P : Sample L → Prop} {p : ℝ}

theorem event_sums (hl : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ B) (P : Sample L → Prop)
    (i : Axis) :
    ∃ p q : ℝ,
      HasSum (fun z : Sample L => if P z then density r B z else 0) p ∧
      HasSum (fun z : Sample L => if P z then density r B z * withinCycle i z else 0) q := by
  have hh (z : Sample L) : 0 ≤ density r B z := mass_nonneg hr hb _
  have hw (z : Sample L) : 0 ≤ density r B z * withinCycle i z :=
    mul_nonneg (hh z) (within_nonneg _ _)
  have hk {f : Sample L → ℝ} (hf : ∀ z, 0 ≤ f z) (hs : Summable f) :
      Summable fun z => if P z then f z else 0 := by
    refine Summable.of_nonneg_of_le ?_ ?_ hs
    all_goals intro z; split <;> first | exact le_rfl | exact hf z
  exact ⟨_,_,(hk hh (probability L hr hb).summable).hasSum,
    (hk hw (within_sum hl hr hb i).summable).hasSum⟩

theorem event_bound [DecidablePred P] (hl : 3 ≤ L) (hr : 0 < r) (ht : 0 < s) (hu : 512*r ≤ 1)
    (i : Axis)
    (hp : HasSum (fun z : Sample L => if P z then density r (beta s r) z else 0) p)
    (hq : HasSum (fun z : Sample L => if P z then
      density r (beta s r) z * withinCycle i z else 0) q) :
    q ≤ baseCost s * (L:ℝ)^4 * p + 4*Real.exp (-(L:ℝ)) := by
  obtain ⟨F,hF,hF'⟩ := hop_moment hl hr hu ht
  have hm : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have he := (hp.mul_left (baseCost s * (L:ℝ)^4)).add (hF.mul_left (tailCost s L))
  refine (hasSum_le (fun z => ?_) hq he).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hF' (tailCost_pos s L).le).trans (tailCost_estimate hm s)))
  have hd : 0 ≤ density r (beta s r) z := mass_nonneg hr.le (beta_pos ht hr).le _
  split
  · refine (mul_le_mul_of_nonneg_left
      ((bound_within (by omega : 0 < L) i z).trans (split_hops (s := s) hm _)) hd).trans_eq ?_
    ring
  have := tailCost_pos s L
  rw [mul_zero,zero_add]
  positivity

end Mott.Wind
