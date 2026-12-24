module

public import Mott.Toggle
public import Mott.Erase

/-! # Change of activity and vacancy probabilities in a finite hard-core gas -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w v : Ω → ℝ} {D E : Finset V} {A T : Finset Ω} {p q : Ω} {x : V}
  {a b δ : ℝ}


theorem adjust (hp : p ∈ F.objects D) (he : ∀ q, q ≠ p → v q = w q)
    (g : Finset Ω → ℝ) :
    F.massOn v D g = F.massOn w D g +
      (v p - w p) * F.massOn w (D \ F.ban p) (fun A => g (insert p A)) := by
  have hs : ∑ A ∈ F.bags D, (if p ∈ A then
      (v p - w p) * ((∏ q ∈ A.erase p, w q) * g A) else 0) =
      (v p - w p) * F.massOn w (D \ F.ban p) (fun A => g (insert p A)) := by
    rw [← sum_filter,massOn,mul_sum]
    refine sum_bij' (fun A _ => A.erase p) (fun B _ => insert p B)
      (fun _ h => F.bags_erase (mem_filter.mp h).1 (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨F.bags_insert hp h,mem_insert_self _ _⟩)
      (fun _ h => insert_erase (mem_filter.mp h).2)
      (fun _ h => erase_insert (F.fresh hp h)) ?_
    intro A h
    rw [insert_erase (mem_filter.mp h).2]
  rw [← hs,massOn,massOn,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases ht : p ∈ A
  · have h : ∏ q ∈ A.erase p, v q = ∏ q ∈ A.erase p, w q :=
      prod_congr rfl fun q hq => he q (mem_erase.mp hq).1
    rw [ite_eq_left ht,← mul_prod_erase _ v ht,← mul_prod_erase _ w ht,h]
    ring
  rw [ite_eq_right ht,add_zero,prod_congr rfl (show ∀ q ∈ A, v q = w q from
    fun q hq => he q (by rintro rfl; contradiction))]

theorem adjustZ (hp : p ∈ F.objects D) (he : ∀ q, q ≠ p → v q = w q) :
    F.partition v D = F.partition w D + (v p - w p) * F.partition w (D \ F.ban p) := by
  simpa only [massOn_const,mul_one] using F.adjust hp he (fun _ => 1)

theorem partition_congr (hc : ∀ p ∈ F.objects D, v p = w p) :
    F.partition v D = F.partition w D :=
  sum_congr rfl fun _ ha => prod_congr rfl fun _ hp => hc _ ((F.mem_bags.mp ha).1 hp)

theorem larger_partition (hw : ∀ p, 0 ≤ w p) (hv : ∀ p, w p ≤ v p) (hT : T ⊆ F.objects D)
    (he : ∀ p ∈ F.objects D, p ∉ T → v p = w p) :
    F.partition v D ≤ Real.exp (∑ p ∈ T, (v p - w p)) * F.partition w D := by
  induction T using Finset.induction_on generalizing v with
  | empty =>
    rw [F.partition_congr (w := w) (fun p hp => he p hp (notMem_empty _)),sum_empty,
      Real.exp_zero,one_mul]
  | @insert p T hn ih =>
    let u := Function.update v p (w p)
    have hu (q) : w q ≤ u q := by
      by_cases h : q = p
      · simp [h,u]
      rw [show u q = v q from Function.update_of_ne h _ _]; exact hv q
    have huv (q) (h : q ≠ p) : v q = u q := (Function.update_of_ne h _ _).symm
    obtain ⟨hp,hs⟩ := insert_subset_iff.mp hT
    have hb := ih hu hs (by
      intro q hq hq'
      by_cases h : q = p
      · simp [h,u]
      rw [← huv q h]
      exact he q hq (by simp [h,hq']))
    rw [sum_congr (s₁ := T) (s₂ := T) rfl (g := fun p => v p - w p)
      (fun q hq => by rw [huv q (by rintro rfl; contradiction)])] at hb
    have hnn (q) := (hw q).trans (hu q)
    rw [F.adjustZ hp huv,show u p = w p from Function.update_self _ _ _,
      sum_insert hn,Real.exp_add,mul_assoc]
    calc
      _ ≤ F.partition u D + (v p - w p) * F.partition u D :=
        add_le_add_right (mul_le_mul_of_nonneg_left (F.partition_mono hnn sdiff_subset)
          (sub_nonneg.mpr (hv p))) _
      _ = (v p - w p + 1) * F.partition u D := by ring
      _ ≤ _ := mul_le_mul (Real.add_one_le_exp _) hb (F.partition_pos hnn _).le
        (Real.exp_pos _).le

structure Sparse (w : Ω → ℝ) (a : ℝ) : Prop where
  pos : ∀ p, 0 ≤ w p
  scale : 0 ≤ a
  low : ∀ D x, ∑ p ∈ F.hits D x, w p ≤ a

omit [DecidableEq Ω] in
theorem Sparse.mono (h : F.Sparse w a) (hv : ∀ p, 0 ≤ v p) (he : ∀ p, v p ≤ w p) :
    F.Sparse v a :=
  ⟨hv,h.scale,fun D x => (sum_le_sum fun p _ => he p).trans (h.low D x)⟩

theorem Sparse.vacant (h : F.Sparse w a) (D E : Finset V) :
    F.partition w D ≤ Real.exp (E.card * a) * F.partition w (D \ E) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert x E hx ih =>
    have he : D \ insert x E = (D \ E).erase x := by ext; simp; tauto
    rw [he,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add,
      mul_assoc]
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    let R := D \ E
    calc
      _ = F.partition w (R.erase x) +
          ∑ p ∈ F.hits R x, w p * F.partition w (R \ F.ban p) := F.deletionZ w R x
      _ ≤ F.partition w (R.erase x) +
          ∑ p ∈ F.hits R x, w p * F.partition w (R.erase x) :=
        add_le_add_right (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (F.partition_mono h.pos (F.ban_erase hp)) (h.pos p)) _
      _ ≤ Real.exp a * F.partition w (R.erase x) := by
        rw [← sum_mul,add_comm,← add_one_mul]
        exact mul_le_mul_of_nonneg_right ((add_le_add_left (h.low R x) 1).trans
          (Real.add_one_le_exp _)) (F.partition_pos h.pos _).le

end Mott.Catalogue
