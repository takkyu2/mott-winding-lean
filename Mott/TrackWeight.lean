module

public import Mott.ApplyTracks

/-! # The two independent kinetic factors and their total before reweighting -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} [NeZero p]
  {B : Matrix S S ℝ} {h t r : ℝ} {a c : ℕ} {u : Occ S p} {x y : S}

namespace Parcel
variable {D E : Parcel S} {d e : PathsIn S T} {z : Strip S p T} {i : Fin p}

def raw (D : Parcel S) (B : Matrix S S ℝ) (t : ℝ) (d : PathsIn S T) :=
  Steps.weight (Steps.hop B t) D.left d.1 * Steps.weight (Steps.hop B t) D.right d.2

def price (D : Parcel S) (B : Matrix S S ℝ) (t : ℝ) (T : ℕ) :=
  ∑ d ∈ D.menu T, D.raw B t d

def Reach (D : Parcel S) (B : Matrix S S ℝ) (r : ℝ) (a : ℕ) :=
  Steps.Access D.region B r a D.left D.right ∧ Steps.Access D.region B r a D.right D.left

theorem Reach.price_le (ha : D.Reach B r a) (hb : ∀ x y, 0 ≤ B x y)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hc : c*t*r ≤ 1) :
    (c*t*r)^(2*a) ≤ D.price B t (a*c) := by
  unfold price raw menu
  rw [sum_product,← sum_mul_sum,two_mul,pow_add,Steps.track_sum,Steps.track_sum]
  exact mul_le_mul (ha.1.lower hb ht hr hc) (ha.2.lower hb ht hr hc)
    (by positivity) (entries_pow_nonneg (Steps.restrict_nonneg _ hb ht) _ _ _)

def atSlot (z : Strip S p T) (j : Fin T) := Steps.start (place z.1.1) z.2 j
def action (h : ℝ) (z : Strip S p T) :=
  ∑ j, diagonalEnergy h (occupation (atSlot z j))

def kinetic (B : Matrix S S ℝ) (t : ℝ) (z : Strip S p T) (i : Fin p) :=
  Steps.weight (Steps.hop B t) (place z.1.1 i) (column z i)

omit [DecidableEq S] [NeZero p] in
theorem atSlot_col (z : Strip S p T) (j : Fin T) (i : Fin p) :
    atSlot z j i = Steps.start (place z.1.1 i) (column z i) j :=
  Steps.at_map (fun v => v i) (place z.1.1) z.2 j.castSucc

omit [NeZero p] in
theorem factor (B : Matrix S S ℝ) (h t : ℝ) (z : Strip S p T) :
    Steps.weight (slice p h B t) (place z.1.1) z.2 =
      Real.exp (-t * action h z) * ∏ i, kinetic B t z i := by
  unfold Steps.weight
  simp only [slice_apply,parallelStep,Matrix.of_apply,prod_mul_distrib,action,
    mul_sum,Real.exp_sum]
  congr 1
  rw [prod_comm]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  exact congrArg (fun v => leg B t v (z.2 j i)) (atSlot_col z j i)

omit [NeZero p] in
theorem Quiet.still (hq : D.Quiet z) (hB : ∀ x, B x x = 0)
    (hi : D.Ends (place z.1.1 i)) : kinetic B t z i = 1 := by
  rw [kinetic,hq i hi]
  simp [Steps.weight,Steps.start,Steps.hop,leg,hB]

theorem kinetic_put (ha : D.Active z.1.1) (hq : D.Quiet z) (hB : ∀ x, B x x = 0)
    (d : PathsIn S T) :
    ∏ i, kinetic B t (D.put d z) i = D.raw B t d * ∏ i, kinetic B t z i := by
  let i := resident z.1.1 D.left
  let k := resident z.1.1 D.right
  have hi := place_resident ha.1
  have hk := place_resident ha.2.1
  have hm : k ∈ univ.erase i := mem_erase.mpr ⟨ha.ne.symm,mem_univ _⟩
  have hl : ∏ j ∈ (univ.erase i).erase k, kinetic B t (D.put d z) j =
      ∏ j ∈ (univ.erase i).erase k, kinetic B t z j := by
    refine prod_congr rfl fun j hj => ?_
    have hn : ¬D.Ends (place z.1.1 j) := by
      rintro (he|he)
      · exact (mem_erase.mp (mem_erase.mp hj).2).1 ((resident_place ha.1).mp he)
      exact (mem_erase.mp hj).1 ((resident_place ha.2.1).mp he)
    rw [kinetic,put_occ,column_same hn]; rfl
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (kinetic B t z) (mem_univ i),
    ← mul_prod_erase _ _ hm,← mul_prod_erase _ (kinetic B t z) hm,hl,
    hq.still hB (.inl hi),hq.still hB (.inr hk),one_mul,one_mul]
  unfold i k
  rw [kinetic,put_occ,hq.first_column ha,hi,kinetic,put_occ,hq.second_column ha,hk,
    ← mul_assoc,raw]

end Parcel
end Mott
