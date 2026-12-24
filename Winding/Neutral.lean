module

public import Winding.Insertion
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The neutral sector for small charge intensity

Erase every charged object. With the neutral part fixed we can overcount
the allowed charged sets by a full powerset. Averaging the logarithm of
this overcount only costs the mean activity of the present objects.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w f g : Ω → ℝ} {D E : Finset V} {R A B : Finset Ω}
  {p : Ω} {ρ : ℝ} {Q : Ω → ℤ}

theorem fiber_weight (hw : ∀ p, 0 ≤ w p) (D : Finset V) (R U : Finset Ω) :
    (∑ A ∈ F.bags D with A \ R = U, ∏ p ∈ A, w p) ≤
      (∏ p ∈ U, w p) * Real.exp (F.avail w D R U) := by
  let T := R.filter fun p => U ∈ F.bags (D \ F.ban p)
  have he : F.avail w D R U = ∑ p ∈ T, w p := (sum_filter _ _).symm
  calc
    _ ≤ ∑ B ∈ T.powerset, (∏ p ∈ U, w p) * (∏ p ∈ B, w p) := by
      apply sum_le_sum_of_injOn (fun A => A ∩ R)
      · intro A ha B hb h
        have h₁ := (mem_filter.mp ha).2
        have h₂ := (mem_filter.mp hb).2
        change A ∩ R = B ∩ R at h
        calc
          A = A \ R ∪ A ∩ R := (sdiff_union_inter _ _).symm
          _ = B \ R ∪ B ∩ R := by rw [h₁,h₂,h]
          _ = B := sdiff_union_inter _ _
      · intro B hb
        obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
        obtain ⟨ha,hu⟩ := mem_filter.mp ha
        refine mem_powerset.mpr fun p hp => ?_
        obtain ⟨hp,hr⟩ := mem_inter.mp hp
        refine mem_filter.mpr ⟨hr, ?_⟩
        rw [← hu]
        exact F.bags_subset (F.bags_erase ha hp) (fun q hq => mem_erase.mpr
          ⟨fun he => (mem_sdiff.mp hq).2 (he.symm ▸ hr), (mem_sdiff.mp hq).1⟩)
      · intro A ha
        rw [← (mem_filter.mp ha).2, ← prod_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
      · exact fun _ _ _ => mul_nonneg (prod_nonneg fun p _ => hw p)
          (prod_nonneg fun p _ => hw p)
    _ ≤ _ := by
      rw [← mul_sum,← prod_add_one,he,Real.exp_sum]
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p _ => add_nonneg (hw p) zero_le_one)
        (fun _ _ => Real.add_one_le_exp _)) (prod_nonneg fun p _ => hw p)

theorem erase_charged (hw : ∀ p, 0 ≤ w p)
    (hr : ∀ p ∈ F.objects D, p ∉ R → Q p = 0) :
    F.massOn w D (fun A => Real.exp (-F.avail w D R (A \ R))) ≤ F.coeff w Q D 0 := by
  have hm : ∀ A ∈ F.bags D, A \ R ∈ (F.bags D).filter (fun U => charge Q U = 0) := by
    refine fun A ha => mem_filter.mpr ⟨F.bags_subset ha sdiff_subset, ?_⟩
    exact sum_eq_zero fun p hp => hr p ((F.mem_bags.mp ha).1 (mem_sdiff.mp hp).1)
      (mem_sdiff.mp hp).2
  have he : F.coeff w Q D 0 =
      ∑ A ∈ F.bags D with charge Q A = 0, ∏ p ∈ A, w p := by
    rw [coeff,massOn,sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : charge Q A = 0 <;> simp [flag,h]
  rw [he,massOn,← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun U _ => ?_
  calc
    _ = (∑ A ∈ F.bags D with A \ R = U, ∏ p ∈ A, w p) *
        Real.exp (-F.avail w D R U) := by
      rw [sum_mul]
      exact sum_congr rfl fun A ha => by rw [(mem_filter.mp ha).2]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (F.fiber_weight hw D R U) (Real.exp_pos _).le).trans ?_
      rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem erase_cost (hw : ∀ p, 0 ≤ w p) (hc : F.LocalBudget w D R ρ)
    (ht : ∀ p ∈ F.objects D, mark R p + (if p ∈ R then ρ * (F.ban p).card else 0) ≤ f p) :
    F.massOn w D (fun A => F.avail w D R (A \ R)) ≤
      F.partition w D * F.mean w f D := by
  have hi : F.massOn w D (F.avail w D R) = F.massOn w D (count R) := by
    simpa only [mul_one] using
      (F.avail_int w D R (fun _ => 1)).trans (F.mark_int w hc.1 (fun _ => 1)).symm
  let c := fun A : Finset Ω => ∑ p ∈ A ∩ R, ρ * (F.ban p).card
  calc
    _ ≤ F.massOn w D (fun A => F.avail w D R A + c A) := by
      refine F.massOn_le hw fun A ha => ?_
      have he : A \ R = A \ (A ∩ R) := by ext; simp
      rw [he]
      exact F.remove_cost hw hc ha inter_subset_left
    _ ≤ _ := by
      rw [massOn_add,hi,← massOn_add,← F.mean_eq hw]
      refine F.massOn_le hw fun A ha => ?_
      convert sum_le_sum (s := A) (fun p hp => ht p ((F.mem_bags.mp ha).1 hp)) using 1
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter]
      rfl

theorem partition_from_erase (hw : ∀ p, 0 ≤ w p)
    (hr : ∀ p ∈ F.objects D, p ∉ R → Q p = 0)
    {a : ℝ} (ha : F.massOn w D (fun A => F.avail w D R (A \ R)) ≤
      F.partition w D * a) :
    F.partition w D ≤ Real.exp a * F.coeff w Q D 0 := by
  calc
    _ ≤ F.massOn w D (fun A => a - F.avail w D R (A \ R) + 1) := by
      rw [massOn_add,massOn_sub,massOn_const,massOn_const,mul_one]
      linarith
    _ ≤ F.massOn w D (fun A => Real.exp a * Real.exp (-F.avail w D R (A \ R))) := by
      refine F.massOn_le hw fun A _ => ?_
      rw [← Real.exp_add,← sub_eq_add_neg]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [massOn_mul]
      exact mul_le_mul_of_nonneg_left (F.erase_charged hw hr) (Real.exp_pos _).le

end Mott.Catalogue
