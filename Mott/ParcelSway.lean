module

public import Mott.SingleSites

/-! # Counting the parcels where a threshold-dependent weight can change -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Parcel S} {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Parcel S}
variable {q : Tip S p} {x y : S}

namespace Parcel

omit [DecidableEq S] in
theorem act_changes (D : Parcel S) (q : Tip S p) (k : ℕ) :
    (changeSet k q.2 (D.act q).2).card ≤ 2*k := by
  by_cases ha : D.Active q.1
  · simp only [act,op,ite_eq_left ha]
    exact (exchange_flip _ _ _).changes ha.ne k
  simp [changeSet,act,op,ha]

omit [DecidableEq S] in
theorem member_act (D : Parcel S) (q : Tip S p) (x : S) (k : ℕ)
    (h : resident q.1 x ∉ changeSet k q.2 (D.act q).2) :
    (D.act q).member k x = q.member k x := by
  have he : Long k q.2 (resident q.1 x) ↔ Long k (D.act q).2 (resident q.1 x) := by
    by_contra hu; exact h (mem_filter.mpr ⟨mem_univ _,hu⟩)
  rw [Tip.member,Tip.member,he]; rfl

def Uses (F : ι → Parcel S) (W : ι → Tip S p → ℝ) (k : ℕ) :=
  ∀ i q q', (∀ x ∈ (F i).region, q.member k x = q'.member k x) → W i q = W i q'

omit [Fintype ι] in
theorem Uses.flag_le (h : Uses F W k) (i j : ι) (q : Tip S p) :
    flag (W j ((F i).act q) ≠ W j q) ≤
      (((F j).slots q.1 ∩ changeSet k q.2 ((F i).act q).2).card : ℝ) := by
  by_cases hn : W j ((F i).act q) = W j q
  · rw [flag_zero (not_not.mpr hn)]; exact Nat.cast_nonneg _
  rw [flag_one hn]
  suffices ht : ((F j).slots q.1 ∩ changeSet k q.2 ((F i).act q).2).Nonempty by
    exact_mod_cast Nat.succ_le_iff.mpr ht.card_pos
  by_contra hc
  apply hn
  apply h
  intro x hx
  by_cases hs : q.Seen x
  · apply member_act
    exact fun hu => hc ⟨_,mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(place_resident hs).symm ▸ hx⟩,hu⟩⟩
  have hs' : ¬ ((F i).act q).Seen x := hs
  simp [Tip.member,flag,hs,hs']

theorem Uses.sway (h : Uses F W k) (hK : 0 ≤ K) (hw : ∀ i q, |W i q| ≤ K)
    (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region) :
    Sway (fun i => (F i).act) W K (2*k) := by
  refine ⟨hK,hw,fun i q => ?_⟩
  let U := changeSet k q.2 ((F i).act q).2
  let V := fun j => (F j).slots q.1 ∩ U
  refine (sum_le_sum (fun j _ => h.flag_le i j q)).trans ?_
  rw [← Nat.cast_sum,Nat.cast_le]
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint V := by
    intro j _ l _ hn
    exact (slots_disjoint (ha j l hn) q.1).mono inter_subset_left inter_subset_left
  refine le_trans ?_ ((F i).act_changes q k)
  change ∑ j, (V j).card ≤ U.card
  rw [← card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

end Parcel
end Mott
