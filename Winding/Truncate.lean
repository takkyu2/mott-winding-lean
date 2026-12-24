module

public import Winding.ReachMass
public import Winding.Tests

/-! # Removing selected short cycles from the marked count drift -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512
variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α : ℝ}
  {A B C : Weighted S}

def tiny (E : Finset (Fin p)) (f : Wiring p) (k : ℕ) :=
  univ.filter fun i => Live f E i ∧ ¬Long k f i

def tollSmall (E : Finset (Fin p)) (q : Tip S p) (k : ℕ) (x : S) :=
  flag (q.Seen x ∧ resident q.1 x ∈ tiny E q.2 k)

omit [NeZero p] in
theorem tiny_card (E : Finset (Fin p)) (f : Wiring p) (k : ℕ) :
    (tiny E f k).card ≤ E.card*k := by
  let U := E.filter fun i => ¬Long k f i
  have hs : tiny E f k ⊆ U.biUnion (orbit f) := by
    intro x hx
    obtain ⟨_,⟨i,hi,hs⟩,hk⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hi,mt (long_same hs).mp hk⟩,mem_orbit.mpr hs⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  have hh (i) (hi : i ∈ U) : (orbit f i).card ≤ k := le_of_not_gt (mem_filter.mp hi).2
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem raw_correction (E : Finset (Fin p)) (q : Tip S p) (k : ℕ) (x y : S) :
    2*q.coupled k x y - blend E q k x y =
      q.member k x * q.member k y * drift E q.2 (resident q.1 x) (resident q.1 y) := by
  have hu := q.by_cycles k x y
  simp only [Tip.entry,mul_mul_mul_comm (q.member k x) _ (q.member k y),
    ← mul_sum,cycleAt_same] at hu
  rw [← hu,blend,score]
  ring

omit [NeZero p] in
theorem drift_live {f : Wiring p} {i j : Fin p} (h : drift E f i j ≠ 0) :
    Live f E i ∧ Live f E j := by
  by_contra hn
  have hp : ¬paired f E i j := fun h => hn ⟨h.1,(live_same h.2).mp h.1⟩
  have ht : ¬together f E i j := fun ⟨_,hi,hj⟩ => hn ⟨hi.live,hj.live⟩
  apply h
  rw [drift,flag_zero hp,flag_zero ht]
  rcases not_and_or.mp hn with hu|hu <;> rw [flag_zero hu] <;> ring

def countTest (E : Finset (Fin p)) (q : Tip S p) := hitCount E q.2

theorem increment_error (E : Finset (Fin p)) (q : Tip S p) (k : ℕ) (D : Parcel S) :
    |(2*q.coupled k D.left D.right - blend E q k D.left D.right) -
      incrementAt (countTest E) D q| ≤ tollSmall E q k D.left + tollSmall E q k D.right := by
  rw [raw_correction]
  have hp : 0 ≤ tollSmall E q k D.left + tollSmall E q k D.right :=
    add_nonneg (flag_nonneg _) (flag_nonneg _)
  by_cases he : q.Seen D.left ∧ q.Seen D.right
  swap
  · have ha : ¬D.Active q.1 := fun h => he ⟨h.1,h.2.1⟩
    have hn : D.act q = q := by simp [Parcel.act,Parcel.op,ha]
    rw [incrementAt,hn,sub_self]
    rcases not_and_or.mp he with hx|hy
    · simpa [Tip.member,flag,hx] using hp
    simpa [Tip.member,flag,hy] using hp
  have ho : D.op q.1 = swap (resident q.1 D.left) (resident q.1 D.right) := by
    by_cases h : D.left = D.right
    · simp [Parcel.op,h,Parcel.Active]; rfl
    exact ite_eq_left (show D.Active q.1 from ⟨he.1,he.2,h⟩)
  have hd : incrementAt (countTest E) D q =
      drift E q.2 (resident q.1 D.left) (resident q.1 D.right) := by
    simp only [incrementAt,countTest,Parcel.act,ho]
    exact drift_formula (exchange_flip _ _ _) _
  by_cases hz : drift E q.2 (resident q.1 D.left) (resident q.1 D.right) = 0
  · rw [hd,hz,mul_zero,sub_self,abs_zero]; exact hp
  obtain ⟨ha,hb⟩ := drift_live hz
  have hh := hitSteps E D q
  change |incrementAt (countTest E) D q| ≤ 1 at hh
  by_cases hl : Long k q.2 (resident q.1 D.left)
  · by_cases hr : Long k q.2 (resident q.1 D.right)
    · rw [hd,Tip.member,Tip.member,flag_one ⟨he.1,hl⟩,flag_one ⟨he.2,hr⟩,one_mul,
        one_mul,sub_self,abs_zero]
      exact hp
    rw [show q.member k D.right = 0 from flag_zero (fun h => hr h.2),mul_zero,zero_mul,
      zero_sub,abs_neg,show tollSmall E q k D.right = 1 from
        flag_one ⟨he.2,mem_filter.mpr ⟨mem_univ _,hb,hr⟩⟩]
    exact hh.trans (le_add_of_nonneg_left (flag_nonneg _))
  rw [show q.member k D.left = 0 from flag_zero (fun h => hl h.2),zero_mul,zero_mul,
    zero_sub,abs_neg,show tollSmall E q k D.left = 1 from
      flag_one ⟨he.1,mem_filter.mpr ⟨mem_univ _,ha,hl⟩⟩]
  exact hh.trans (le_add_of_nonneg_right (flag_nonneg _))

end Mott.Wind
