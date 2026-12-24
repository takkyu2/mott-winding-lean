module

public import Winding.Giant

/-! # Checking the displacement quotient, integrability and the physical finite-volume identity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C : ℝ}

theorem quotient_turns (hL : 0 < L) (i : Axis) (z : Sample L) (hz : density r B z ≠ 0)
    (C : Finset (Particle L)) (hc : C ∈ cycles z.2.1) :
    turns i z.2.2.2 C = (turn z.2.2.2 i C : ℝ) := by
  rw [turns,cycle_lift z.2 hz i C hc,Int.cast_mul,Int.cast_natCast]
  field_simp

theorem total_quotient (hL : 0 < L) (i : Axis) (z : Sample L) (hz : density r B z ≠ 0) :
    (∑ C ∈ cycles z.2.1, turns i z.2.2.2 C) = (winding z.2.2.2 i : ℝ) := by
  rw [sum_congr rfl (quotient_turns hL i z hz),← Int.cast_sum,turn_sum]

theorem quotient_pairs (hL : 0 < L) (i : Axis) (z : Sample L) (hz : density r B z ≠ 0)
    (f : ℝ → ℝ) :
    (∑ C ∈ cycles z.2.1, ∑ D ∈ (cycles z.2.1).erase C,
      f (turns i z.2.2.2 C * turns i z.2.2.2 D)) =
    ∑ C ∈ cycles z.2.1, ∑ D ∈ (cycles z.2.1).erase C,
      f ((turn z.2.2.2 i C : ℝ) * turn z.2.2.2 i D) := by
  refine sum_congr rfl fun C hc => sum_congr rfl fun D hd => ?_
  rw [quotient_turns hL i z hz C hc,quotient_turns hL i z hz D (mem_of_mem_erase hd)]

theorem weighted_eq {f g : Sample L → ℝ}
    (he : ∀ z, density r B z ≠ 0 → f z = g z) :
    (fun z => density r B z * f z) = fun z => density r B z * g z := by
  funext z
  by_cases hz : density r B z = 0
  · rw [hz,zero_mul,zero_mul]
  rw [he z hz]

theorem exponential_turns (hL : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ B) (i : Axis) (a : ℝ) :
    Summable fun z : Sample L =>
      density r B z * Real.exp (a * ∑ C ∈ cycles z.2.1, |turns i z.2.2.2 C|) := by
  refine Summable.of_norm_bounded
    (generating_sum L hr hb (Real.exp |a|) (Real.exp_pos _).le).summable ?_
  intro z
  have hm : 0 ≤ density r B z := mass_nonneg hr hb z.2
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hz : density r B z = 0
  · rw [hz,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ hm
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm (z.1:ℝ)]
  refine mul_le_mul (le_abs_self _) ?_ (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  refine le_trans (sum_congr rfl (fun C hc => congrArg abs (quotient_turns hL i z hz C hc))).le ?_
  exact (total_variation _ _ _).trans (Nat.cast_le.mpr (hops_le _))

theorem expected_total (hL : 0 < L) (hU : 0 < U) (hr : 0 ≤ r) (hb : 0 < β) (i : Axis) :
    HasSum (fun z : Sample L => density r (β*U) z * (winding z.2.2.2 i : ℝ)^2)
      (β * L * helicity L U r β i) := by
  have hB := (mul_pos hb hU).le
  have hs : HasSum (fun z : Sample L => density r (β*U) z * selfTerm i z.2)
      (I L r (β*U) i) := (integrable_self L hr hB i).expectation
  have hc : HasSum (fun z : Sample L => density r (β*U) z * crossTerm i z.2)
      (J L r (β*U) i) := (integrable_cross L hr hB i).expectation
  have he := hs.add hc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hw,_⟩ := finite_volume hL hU hr hb i
  simpa only [← mul_add,square_split,split L hr hB i,hw] using he

theorem physical_finite : Spec.Finite := by
  intro L hl U t β hU ht hb i
  let r := t/U
  let B := β*U
  have hr : 0 ≤ r := div_nonneg ht hU.le
  have hB : 0 ≤ B := (mul_pos hb hU).le
  have hL : 0 < L := hl
  refine ⟨finite_volume hl hU hr hb i,fun h => nearest_iff h,seam_support hl hr hB,?_,
    exponential_turns hL hr hB i,?_,?_,?_,expected_total hl hU hr hb i⟩
  · exact fun z hz => ⟨quotient_turns hL i z hz.ne',total_quotient hL i z hz.ne'⟩
  · rw [weighted_eq (r := r) (B := B) (f := absolutePairs i) (g := fun z => crossAbs i z.2)
      (fun z hz => quotient_pairs hL i z hz abs)]
    exact integrable_abs_pairs L hr hB i
  · rw [weighted_eq (r := r) (B := B) (f := withinCycle i) (g := fun z => selfTerm i z.2)
      (fun z hz => sum_congr rfl (fun C hc => congrArg (· ^ 2) (quotient_turns hL i z hz C hc)))]
    exact (integrable_self L hr hB i).expectation
  rw [weighted_eq (r := r) (B := B) (f := betweenCycles i) (g := fun z => crossTerm i z.2)
    (fun z hz => quotient_pairs hL i z hz id)]
  exact (integrable_cross L hr hB i).expectation

end Mott.Wind
