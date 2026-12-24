module

public import Mott.Central

/-! # Marked objects as a unit change of charge
The availability of an insertion depends on the whole remaining configuration. -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w f : Ω → ℝ} {D E : Finset V} {A : Finset Ω} {p q : Ω} {x : V}

variable {R : Finset Ω} {d : ℝ} {Q : Ω → ℤ}

def mark (R : Finset Ω) (p : Ω) := flag (p ∈ R)

def count (R : Finset Ω) (A : Finset Ω) := ∑ p ∈ A, mark R p

def avail (w : Ω → ℝ) (D : Finset V) (R : Finset Ω) (A : Finset Ω) :=
  ∑ p ∈ R, if A ∈ F.bags (D \ F.ban p) then w p else 0

def charge (Q : Ω → ℤ) (A : Finset Ω) := ∑ p ∈ A, Q p

omit [DecidableEq V] [DecidableEq Ω] [Fintype Ω] in
theorem mark_nonneg (R : Finset Ω) (p : Ω) : 0 ≤ mark R p := flag_nonneg _

omit [DecidableEq V] [DecidableEq Ω] [Fintype Ω] in
theorem mark_le (R : Finset Ω) (p : Ω) : mark R p ≤ 1 := by
  unfold mark flag; split <;> norm_num

omit [DecidableEq V] [DecidableEq Ω] [Fintype Ω] in
theorem count_nonneg (R : Finset Ω) (A : Finset Ω) : 0 ≤ count R A :=
  sum_nonneg fun p _ => mark_nonneg R p

omit [DecidableEq V] [DecidableEq Ω] [Fintype Ω] in
theorem count_le (R : Finset Ω) (A : Finset Ω) : count R A ≤ R.card := by
  have he : count R A = ∑ p ∈ A, if p ∈ R then (1:ℝ) else 0 := by
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ R <;> simp [hp,mark,flag]
  rw [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)

theorem avail_nonneg (hw : ∀ p, 0 ≤ w p) (D : Finset V) (R A : Finset Ω) :
    0 ≤ F.avail w D R A := sum_nonneg fun p _ => by split; exact hw p; exact le_rfl

theorem mark_int (w : Ω → ℝ) (hr : R ⊆ F.objects D) (g : Finset Ω → ℝ) :
    F.massOn w D (fun A => count R A * g A) =
    ∑ p ∈ R, w p * F.massOn w (D \ F.ban p) (fun A => g (insert p A)) := by
  simp only [count,sum_mul]
  rw [F.campbell w D (fun p A => mark R p * g A)]
  have he : (F.objects D).filter (fun p => p ∈ R) = R := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hr]
  conv_rhs => rw [← he,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ R <;> simp [mark, flag,hp,massOn]

theorem avail_int (w : Ω → ℝ) (D : Finset V) (R : Finset Ω) (g : Finset Ω → ℝ) :
    F.massOn w D (fun A => F.avail w D R A * g A) =
    ∑ p ∈ R, w p * F.massOn w (D \ F.ban p) g := by
  unfold massOn avail
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have he : (F.bags D).filter (fun A => A ∈ F.bags (D \ F.ban p)) =
      F.bags (D \ F.ban p) := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr (F.bags_mono sdiff_subset)]
  conv_rhs => rw [← he,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  split <;> simp [mul_left_comm]

structure Candidates (w : Ω → ℝ) (D : Finset V) (R : Finset Ω) (d : ℝ) : Prop where
  sub : R ⊆ F.objects D
  unique : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → Disjoint (F.supp p) (F.supp q)
  small : ∀ p ∈ R, w p ≤ 1
  few : ∀ p ∈ R, ((F.ban p).card : ℝ) ≤ d
  bound : 1 ≤ d

theorem avail_change (hw : ∀ p, 0 ≤ w p) (hc : F.Candidates w D R d)
    (hp : p ∈ R) (ha : A ∈ F.bags (D \ F.ban p)) :
    |F.avail w D R (insert p A) - F.avail w D R A| ≤ d := by
  have hi := F.bags_insert (hc.sub hp) ha
  unfold avail
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ R, ∑ x ∈ F.ban p, flag (x ∈ F.supp q) := by
      refine sum_le_sum fun q hq => ?_
      by_cases he : Disjoint (F.ban p) (F.supp q)
      · have hiff : insert p A ∈ F.bags (D \ F.ban q) ↔ A ∈ F.bags (D \ F.ban q) := by
          refine ⟨fun h => F.bags_subset h (subset_insert _ _),fun h => F.bags_sdiff.mpr ⟨hi,?_⟩⟩
          intro a hadd
          rcases mem_insert.mp hadd with rfl|hh
          · exact F.ban_symm he
          exact (F.bags_sdiff.mp h).2 _ hh
        rw [if_congr hiff rfl rfl,sub_self,abs_zero]
        exact sum_nonneg fun _ _ => flag_nonneg _
      obtain ⟨x,hx,hq'⟩ := not_disjoint_iff.mp he
      refine le_trans ?_ (single_le_sum (f := fun y => flag (y ∈ F.supp q))
        (fun _ _ => flag_nonneg _) hx)
      rw [flag_one hq']
      have hw' := hw q
      have hs := hc.small q hq
      split <;> split <;> rw [abs_le] <;> constructor <;> linarith
    _ ≤ _ := by
      rw [sum_comm]
      refine le_trans ?_ (hc.few p hp)
      have hi (x : V) : ∑ q ∈ R, flag (x ∈ F.supp q) ≤ 1 := by
        by_cases h : ∃ q ∈ R, x ∈ F.supp q
        · obtain ⟨q,hq,hx⟩ := h
          rw [sum_eq_single_of_mem q hq]
          · rw [flag_one hx]
          exact fun a ha hn => flag_zero (fun hx' => disjoint_left.mp
            (hc.unique _ ha _ hq hn) hx' hx)
        push Not at h
        rw [sum_eq_zero (fun q hq => flag_zero (h q hq))]
        exact zero_le_one
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        sum_le_sum (s := F.ban p) fun x _ => hi x


theorem slides (hw : ∀ p, 0 ≤ w p) (hc : F.Candidates w D R d)
    (hq : ∀ p ∈ R, Q p = -1) {b : ℝ} (hb : d ≤ b) :
    (F.law hw D).Slides (charge Q) (count R) (F.avail w D R) b := by
  refine ⟨fun _ _ => count_nonneg _ _, fun _ _ => F.avail_nonneg hw _ _ _, ?_⟩
  intro f g hfg
  rw [law_eval,law_eval,F.mark_int w hc.sub,F.avail_int]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (F.massOn_le hw (fun A ha => ?_)) (hw p)
  refine hfg _ (F.bags_insert (hc.sub hp) ha) _ (F.bags_mono sdiff_subset ha) ?_
  have he := F.fresh (hc.sub hp) ha
  refine ⟨?_,?_,(F.avail_change hw hc hp ha).trans hb⟩
  · rw [charge,charge,sum_insert he,hq p hp]; omega
  · rw [count,count,sum_insert he,add_sub_cancel_right,mark,flag_one hp,abs_one]
    exact hc.bound.trans hb

theorem mean_mark (hw : ∀ p, 0 ≤ w p) (hr : R ⊆ F.objects D) :
    F.partition w D * F.mean w (mark R) D =
      ∑ p ∈ R, w p * F.partition w (D \ F.ban p) := by
  have he := F.mark_int w hr (fun _ => 1)
  simp only [mul_one,count,F.mean_eq hw,F.massOn_const] at he
  simpa only [mul_one] using he

theorem mean_mark_lower (hw : ∀ p, 0 ≤ w p) (hr : R ⊆ F.objects D)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ p ∈ R, a * (2:ℝ) ^ (F.ban p).card ≤ w p)
    (hs : ∀ E x, ∑ p ∈ F.hits E x, w p ≤ 1) :
    R.card * a ≤ F.mean w (mark R) D := by
  apply le_of_mul_le_mul_left _ (F.partition_pos hw D)
  rw [F.mean_mark hw hr]
  calc
    _ = ∑ _p ∈ R, a * F.partition w D := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      refine (mul_le_mul_of_nonneg_left (F.avoid hw hs D (F.ban p)) ha).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc _ hp) (F.partition_pos hw _).le

end Mott.Catalogue
