module

public import Mott.PhysicalExchange
public import Mott.Tally

/-! # Missed inputs are paid for by jumps and integrated occupation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} [NeZero p]
  {B : Matrix S S ℝ} {h t r : ℝ} {a c : ℕ} {u : Occ S p} {x y : S}

namespace Parcel
variable {D E : Parcel S} {d e : PathsIn S T} {z : Strip S p T} {i : Fin p}
variable {ι : Type} [Fintype ι] {F : ι → Parcel S}

def slots (D : Parcel S) (u : Occ S p) := univ.filter (fun k => place u k ∈ D.region)

def churn (D : Parcel S) (z : Strip S p T) :=
  ∑ j, ∑ i ∈ D.slots z.1.1, flag (atSlot z j i ≠ z.2 j i)

def loss (D : Parcel S) (t : ℝ) (z : Strip S p T) := D.churn z + D.load t z

omit [NeZero p] in
theorem churn_pos (D : Parcel S) (z : Strip S p T) : 0 ≤ D.churn z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nonneg _

omit [NeZero p] in
theorem load_pos (D : Parcel S) (z : Strip S p T) (ht : 0 ≤ t) : 0 ≤ D.load t z :=
  mul_nonneg ht (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)

omit [NeZero p] in
theorem quiet_of_churn (h : D.churn z < 1) : D.Quiet z := by
  intro i hi
  have hm : i ∈ D.slots z.1.1 := mem_filter.mpr ⟨mem_univ _,contained hi⟩
  have he (j : Fin T) : atSlot z j i = z.2 j i := by
    by_contra hn
    have hu := single_le_sum (f := fun k => flag (atSlot z j k ≠ z.2 j k))
      (fun _ _ => flag_nonneg _) hm
    rw [flag_one hn] at hu
    exact h.not_ge (hu.trans (single_le_sum (f := fun j =>
      ∑ k ∈ D.slots z.1.1, flag (atSlot z j k ≠ z.2 j k))
      (fun _ _ => sum_nonneg fun _ _ => flag_nonneg _) (mem_univ j)))
  funext j
  change z.2 j i = _
  have hs : ∀ k : Fin (T+1), Steps.atStep (place z.1.1) z.2 k i = place z.1.1 i := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih =>
      rw [Steps.atStep,Fin.cons_succ,← he]
      exact ih
  simpa only [Steps.atStep,Fin.cons_succ] using hs j.succ

theorem missing (D : Parcel S) (ht : 0 ≤ t) (B : Matrix S S ℝ) (h : ℝ)
    (z : Strip S p T) :
    |flag (D.Active z.1.1) - (D.gate p T B h t).take z| ≤ D.loss t z := by
  have hl := D.load_pos z ht
  have hc := D.churn_pos z
  simp only [gate,Device.take,loss]
  by_cases ha : D.Active z.1.1
  · rw [flag_one ha]
    by_cases he : D.Quiet z ∧ D.load t z ≤ 1
    · rw [flag_one ⟨ha,he⟩,sub_self,abs_zero]; exact add_nonneg hc hl
    rw [flag_zero (fun hh => he hh.2),sub_zero,abs_one]
    exact le_of_not_gt fun hn => he ⟨quiet_of_churn (by linarith),by linarith⟩
  rw [flag_zero ha,flag_zero (fun hh => ha hh.1),sub_self,abs_zero]
  exact add_nonneg hc hl

omit [NeZero p] in
theorem slots_disjoint (ha : Disjoint D.region E.region) (u : Occ S p) :
    Disjoint (D.slots u) (E.slots u) := disjoint_left.mpr fun _ hi hj =>
  disjoint_left.mp ha (mem_filter.mp hi).2 (mem_filter.mp hj).2

omit [NeZero p] in
theorem churn_le (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region) (z : Strip S p T) :
    ∑ i, (F i).churn z ≤ Steps.tally (displaced p S) z := by
  unfold churn Steps.tally
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_biUnion (fun i _ k _ hn => slots_disjoint (ha i k hn) z.1.1)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => flag_nonneg _)

omit [NeZero p] in
theorem load_le (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (ht : 0 ≤ t) (z : Strip S p T) : ∑ i, (F i).load t z ≤ t*T*p := by
  simp only [load,← mul_sum]
  rw [sum_comm,mul_assoc,← nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ ht
  have h (j : Fin T) : (∑ i, ∑ x ∈ (F i).region,
      (number (occupation (atSlot z j)) x : ℝ)) ≤ p := by
    rw [← sum_biUnion (fun i _ k _ hn => ha i k hn)]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans_eq ?_
    rw [← Nat.cast_sum,number_sum]
  simpa only [sum_const,card_univ,Fintype.card_fin] using sum_le_sum (s := univ) fun j _ => h j

end Parcel
end Mott
