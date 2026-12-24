module

public import Winding.ProbeRemainder

/-! # Opposite cubic charges and the first two sectors of the determinant -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (h : ι → ℝ)
  {C₀ E : Finset α}

def quartic := ∑ j, h j ^ 4

def cubic := fun i => h i ^ 3 / 3

def bulkTerm := quartic h / 2 - halfNorm D h univ ^ 2 / 2

def mixed (B : Finset α) :=
  halfMass (signed D univ h) B * halfMass (signed D univ h) (univ \ B)

def pairTerm (B : Finset α) :=
  -flow D univ h B ^ 4 / 12 + halfNorm D h univ * flow D univ h B ^ 2 / 2 +
    mixed D h B - 2 * flow D univ h B * flow D univ (cubic h) B

theorem cubic_charge (hb : D.Built) (A : Finset α) :
    thirdMass (signed D univ h) A = flow D univ (cubic h) A := by
  rw [thirdMass,sum_div,← signed_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hl : ∃ i, x = D.left i
  · obtain ⟨i,rfl⟩ := hl
    simp [signed_left D hb,cubic,gates_all]
  by_cases hr : ∃ i, x = D.right i
  · obtain ⟨i,rfl⟩ := hr
    simp [signed_right D hb,cubic,gates_all]; ring
  simp [signed_other D univ _ (not_exists.mp hl) (not_exists.mp hr)]

theorem global_half (hb : D.Built) :
    halfMass (signed D univ h) univ = halfNorm D h univ := by
  rw [half_row D h hb,halfNorm,gates_all]
  exact sum_congr rfl fun j _ => by simp [flag]; ring

theorem global_fourth (hb : D.Built) :
    fourthMass (signed D univ h) univ = quartic h / 2 := by
  rw [fourthMass,← sum_inputs D hb _ (fun x hl hr => by simp [signed_other D univ h hl hr]),
    quartic,sum_div,sum_div]
  exact sum_congr rfl fun j _ => by
    simp [signed_left D hb,signed_right D hb,gates_all]; ring

theorem top_inside (f : Perm α) : inside f univ = loops f := by
  simp [inside]

theorem all_sealed (f : Perm α) : sealed f univ := by intro x; simp

theorem top_single (f : Perm α) (e : α) :
    (loops f).card = 1 ↔ loop f e = univ := by
  simpa only [all_sealed,true_and,top_inside] using
    (single_iff (f := f) (mem_univ e))

theorem top_twin (f : Perm α) (e : α) :
    (loops f).card = 2 ↔ Twin f univ e := by
  simpa only [all_sealed,true_and,top_inside] using (twin_iff (f := f) (mem_univ e))

theorem top_one_coeff (hb : D.Built) (hs : loop f e = univ) :
    (circuitPoly (signed D univ h) f).coeff 4 = bulkTerm D h := by
  have hu : loops f = {univ} := by
    obtain ⟨A,ha⟩ := card_eq_one.mp ((top_single f e).mpr hs)
    have hx := listed f e
    rw [ha,mem_singleton] at hx
    rw [ha,← hx,hs]
  rw [circuitPoly,hu,prod_singleton,singleton_coefficient _ _ (signed_zero D univ h),
    global_half D h hb,global_fourth D h hb,bulkTerm]

theorem top_two_coeff (hb : D.Built) (ht : Twin f univ e) :
    (circuitPoly (signed D univ h) f).coeff 4 = pairTerm D h (univ \ loop f e) := by
  have hs := twin_shape ht
  rw [top_inside] at hs
  have hh : halfMass (signed D univ h) (univ \ loop f e) +
      halfMass (signed D univ h) (loop f e) = halfNorm D h univ := by
    rw [← global_half D h hb,halfMass,halfMass,halfMass,← add_div,
      sum_sdiff (subset_univ _)]
  rw [circuitPoly,hs,prod_pair (off_ne ht),mul_comm,pair_coefficient]
  · rw [hh,cubic_charge D h hb,netCharge,signed_sum,pairTerm,mixed,Finset.sdiff_sdiff_eq_self (subset_univ _)]
  · rw [netCharge,netCharge,signed_sum,signed_sum,flow_compl D h (subset_univ (loop f e))]
  rw [cubic_charge D h hb,cubic_charge D h hb,flow_compl D (cubic h) (subset_univ (loop f e))]

theorem point_bound (hb : D.Built) (f : Perm α) (e : α) :
    (circuitPoly (signed D univ h) f).coeff 4 ≤
      bulkTerm D h * flag (loop f e = univ) +
      (if Twin f univ e then pairTerm D h (univ \ loop f e) else 0) +
      offset D h (loops f) := by
  have hn : 0 < (loops f).card := card_pos.mpr ⟨_,listed f e⟩
  by_cases hs : loop f e = univ
  · have he := (top_single f e).mpr hs
    rw [top_one_coeff D h hb hs,flag_one hs,
      ite_eq_right (fun ht => ht.different hs),
      offset_zero D h (by omega) (by omega)]
    simp
  rw [flag_zero hs,mul_zero,zero_add]
  have h1 := mt (top_single f e).mp hs
  by_cases ht : Twin f univ e
  · have he := (top_twin f e).mpr ht
    rw [top_two_coeff D h hb ht,ite_eq_left ht,offset_zero D h (by omega) (by omega),add_zero]
  rw [ite_eq_right ht,zero_add]
  have h2 := mt (top_twin f e).mp ht
  by_cases h3 : (loops f).card = 3
  · exact triple_le D h hb h3
  by_cases h4 : (loops f).card = 4
  · exact quad_le D h h4
  rw [circuitPoly,many_zero _ (by omega : 4 < (loops f).card),offset_zero D h h3 h4]

end Mott.Wind.Probe
