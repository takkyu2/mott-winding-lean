module

public import Winding.DetectSecond

/-! # The two orientations of a rooted pair paid from one field variation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}
variable {χ : Finset α → ℝ} {J M P : ℝ}

omit [Fintype α] in
theorem half_pos (A : Finset α) : 0 ≤ halfNorm D h A := sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype α] in
theorem half_le (A : Finset α) : halfNorm D h A ≤ norm2 h :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [Fintype α] in
theorem half_shift (g : ι → ℝ) (hz : ∀ j ∈ gates D B, g j = 0) :
    halfNorm D h B ≤ norm2 (g - h) := by
  refine le_trans (le_of_eq ?_) (half_le D (g-h) B)
  exact sum_congr rfl fun j hj => by rw [Pi.sub_apply,hz j hj,zero_sub,neg_sq]

theorem two_terms (hρ : Distribution ρ) (R : Finset α → ι → ℝ)
    (hd : Disjoint A B) (hB : R B = 0) (hz : ∀ j ∈ gates D B, R A j = 0) :
    weightedPairs D R ρ A B + weightedPairs D R ρ B A ≤
      2 * norm2 (R A - R (A ∪ B)) + netCharge ρ B * norm2 (R (A ∪ B)) := by
  have he := half_shift D (R (A ∪ B)) (R A) hz
  have hl := mul_le_of_le_one_right (half_pos D (R A - R (A ∪ B)) A) (hρ.le A)
  have hr := mul_le_of_le_one_right (half_pos D (R (A ∪ B)) B) (hρ.pair hd)
  have hn : halfNorm D (-R (A ∪ B)) B = halfNorm D (R (A ∪ B)) B := by
    simp [halfNorm]
  simp only [weightedPairs,thirdRate,changeAt,afterAdd,hB,zero_sub,union_comm B A,hn]
  linarith only [he,hr,hl.trans (half_le D _ A),
    mul_le_mul_of_nonneg_left (half_le D (R (A ∪ B)) A) (hρ.nonneg B)]

theorem beam_off (χ : Finset α → ℝ) (p : α) (d : ℝ)
    (hd : Disjoint A B) (j : ι) (hj : j ∈ gates D B) : beam D q χ p d A j = 0 := by
  have hn : j ∉ gates D A := fun he =>
    disjoint_left.mp hd ((mem_gates D).mp he).1 ((mem_gates D).mp hj).1
  simp only [beam,Level.field,voltageGap,extend,ite_eq_right hn,mul_zero]

theorem active_zero (hs : Screen D p ρ δ χ) (d : ℝ)
    (ha : p ∉ A) (hb : p ∉ B) :
    activePair D (beam D q χ p d) ρ A B = 0 := by
  have hx := hs.absent (show p ∉ A ∪ B by simp [ha,hb])
  simp only [activePair,weightedPairs,thirdRate,changeAt,afterAdd,beam_zero D q d hx,
    beam_zero D q d (hs.absent ha),sub_zero,half_zero,zero_mul,zero_add]

end Mott.Wind.Detect
