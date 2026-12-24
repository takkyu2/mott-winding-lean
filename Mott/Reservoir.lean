module

public import Mott.Flow
public import Mott.Counting

/-! # Counting the absorbing pins in each actual cycle
Sampling need not be independent across the tested sites. Only one-point
marginal bounds are used to compare with the global maximum. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {α : Type} {f g : Perm α} {P T E : Finset α} {i j x y a b : α}


def overlap (f : Perm α) (T : Finset α) (i : α) :=
  ∑ j ∈ T, flag (f.SameCycle i j)

def collisions (f : Perm α) (T : Finset α) :=
  ∑ i ∈ T, overlap f T i

theorem overlap_nonneg (f : Perm α) (T : Finset α) (i : α) : 0 ≤ overlap f T i :=
  sum_nonneg fun _ _ => flag_nonneg _

theorem overlap_symm (f : Perm α) (T E : Finset α) :
    ∑ i ∈ T, overlap f E i = ∑ j ∈ E, overlap f T j := by
  unfold overlap
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    congrArg flag (propext ⟨Perm.SameCycle.symm,Perm.SameCycle.symm⟩)

theorem overlap_subset (f : Perm α) (i : α) (h : T ⊆ P) :
    overlap f T i ≤ overlap f P i :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => flag_nonneg _

theorem overlap_le_card (f : Perm α) (i : α) (T : Finset α) :
    overlap f T i ≤ (T.card : ℝ) :=
  (sum_le_sum (s := T) (g := fun _ => (1:ℝ)) (fun j _ => (flag_unit (f.SameCycle i j)).2)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one])

variable [Finite α] [DecidableEq α]

theorem returns_cover (f : Perm α) (T E : Finset α) (i : α) :
    overlap f T i ≤ (returns f (T ∪ E) T : ℝ) + overlap f E i := by
  let σ := nextPin f (T ∪ E)
  let R := T.filter fun j => σ j ∈ T
  let B := T.filter fun j => σ j ∉ T
  have he : overlap f T i = overlap f R i + overlap f B i :=
    (sum_filter_add_sum_filter_not T (fun j => σ j ∈ T) _).symm
  have hsub : B.image σ ⊆ E := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨ht,hn⟩ := mem_filter.mp hk
    exact (mem_union.mp (next_mem f (mem_union_left E ht))).resolve_left hn
  have hB : overlap f B i = overlap f (B.image σ) i := by
    rw [overlap,overlap,sum_image σ.injective.injOn]
    refine sum_congr rfl fun j _ => congrArg flag (propext ?_)
    have hh : f.SameCycle j (σ j) := next_same _ _ _
    exact ⟨fun h => h.trans hh,fun h => h.trans hh.symm⟩
  rw [he,hB]
  exact add_le_add (overlap_le_card f i R) (overlap_subset f i hsub)

/-- The repeated pins of one particle at different times count with their multiplicity. -/
theorem reservoir_count (f : Perm α) (T E : Finset α) {m : ℝ} (hm : T.card ≤ m) :
    collisions f T ≤ m * returns f (T ∪ E) T + ∑ e ∈ E, overlap f T e := by
  refine (sum_le_sum (fun i (_ : i ∈ T) => returns_cover f T E i)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,overlap_symm]
  exact add_le_add (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)) le_rfl

end Mott
