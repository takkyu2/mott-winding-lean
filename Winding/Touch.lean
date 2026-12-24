module

public import Winding.SmallTraffic

/-! # The cost of excluding every arrival and departure in disjoint boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}

def Clean (R : Finset S) (z : Strip S p T) :=
  (∀ x ∈ R, number z.1.1 x = 1) ∧
  ∀ (j : Fin T) (i : Fin p) (x : S), x ∈ R → (z.2 j i = x ↔ place z.1.1 i = x)

def hit (x a b : S) := (if a = x then flag (a ≠ b) else 0) +
  (if b = x then flag (a ≠ b) else 0)

def visits (z : Strip S p T) (x : S) :=
  ∑ j, ∑ i, hit x (atSlot z j i) (z.2 j i)

def bill (z : Strip S p T) (x : S) :=
  flag (number z.1.1 x ≠ 1) + visits z x

omit [Fintype S] in
theorem hit_pos (x a b : S) : 0 ≤ hit x a b := by
  unfold hit
  split_ifs <;> exact add_nonneg (by first | exact flag_nonneg _ | exact le_rfl)
    (by first | exact flag_nonneg _ | exact le_rfl)

theorem visits_pos (z : Strip S p T) (x : S) : 0 ≤ visits z x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_pos _ _ _

theorem bill_pos (z : Strip S p T) (x : S) : 0 ≤ bill z x :=
  add_nonneg (flag_nonneg _) (visits_pos _ _)

theorem quiet_site (h : visits z x < 1) (j : Fin T) (i : Fin p) :
    z.2 j i = x ↔ place z.1.1 i = x := by
  have he (k : Fin T) : z.2 k i = x ↔ atSlot z k i = x := by
    have hs : hit x (atSlot z k i) (z.2 k i) < 1 :=
      lt_of_le_of_lt ((single_le_sum (f := fun l => hit x (atSlot z k l) (z.2 k l))
        (fun _ _ => hit_pos _ _ _) (mem_univ i)).trans
        (single_le_sum (f := fun k => ∑ l, hit x (atSlot z k l) (z.2 k l))
          (fun _ _ => sum_nonneg fun _ _ => hit_pos _ _ _) (mem_univ k))) h
    by_cases hn : atSlot z k i = z.2 k i
    · rw [hn]
    rw [hit,flag_one hn] at hs
    split_ifs at hs <;> first | linarith | tauto
  have hv (k : Fin (T+1)) :
      Steps.atStep (place z.1.1) z.2 k i = x ↔ place z.1.1 i = x := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (he k).trans ih
  exact hv j.succ

theorem clean_of_small (h : ∑ x ∈ R, bill z x < 1) : Clean R z := by
  have hs (x) (hx : x ∈ R) : bill z x < 1 :=
    lt_of_le_of_lt (single_le_sum (fun x _ => bill_pos z x) hx) h
  constructor
  · intro x hx
    by_contra hn
    have hh := hs x hx
    rw [bill,flag_one hn] at hh
    linarith only [hh,visits_pos z x]
  intro j i x hx
  exact quiet_site (lt_of_le_of_lt (le_add_of_nonneg_left (flag_nonneg _)) (hs x hx)) j i

theorem visits_sum (z : Strip S p T) :
    ∑ x, visits z x = 2 * Steps.tally (displaced p S) z := by
  unfold visits Steps.tally
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,Steps.read,displaced,of_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he (a b : S) (v : ℝ) : ∑ x : S, ((if a=x then v else 0) +
      (if b=x then v else 0)) = 2 * v := by simp [sum_add_distrib,two_mul]
  exact he _ _ _

theorem not_unit (n : ℕ) : flag (n ≠ 1) ≤ 2*atom 0 n := by
  rcases n with _|_|n
  · norm_num [flag,atom]
  · norm_num [flag]
  rw [flag_one (by omega : n+2 ≠ 1)]
  unfold atom; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem bill_bound (z : Strip (Site L) (L^3) T) :
    ∑ x, bill z x ≤ 2 * potential z.1.1 + 2 * Steps.tally (displaced _ _) z := by
  simp only [bill,sum_add_distrib,visits_sum]
  refine add_le_add ?_ le_rfl
  rw [← diagonalEnergy_unit_filling 0,diagonalEnergy,mul_sum]
  exact sum_le_sum fun _ _ => not_unit _

variable {ι : Type} [Fintype ι] {F : ι → Parcel S}
theorem expense (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (z : Strip S p T) : ∑ i, flag (¬Clean (F i).region z) ≤ ∑ x, bill z x := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.biUnion fun i => (F i).region)) (fun _ _ _ => bill_pos _ _))
  rw [sum_biUnion (fun i _ j _ hn => ha i j hn)]
  refine sum_le_sum fun i _ => ?_
  unfold flag
  split
  next hn => exact le_of_not_gt (fun h => hn (clean_of_small h))
  exact sum_nonneg fun _ _ => bill_pos _ _


open Economy

def lostCost (r t : ℝ) (T p : ℕ) := (40008 + 20004*t*T) * r^2 * p

theorem expense_mean {F : ι → Parcel (Site L)}
    (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (P : MeshLaw (L^3) J (cubicRates L r) h t) (hr : 0 < r)
    (hs : Light L r t) (hb : 1 ≤ t*J*r^2) (ht : T ≤ J) :
    (P.strip T).eval (fun z => ∑ i, flag (¬Clean (F i).region z)) ≤
      lostCost r t T (L^3) := by
  refine le_trans ((P.strip T).eval_mono (fun z _ => (expense ha z).trans (bill_bound z))) ?_
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,
    P.strip_eval ht (fun z => potential z.1),lostCost]
  linarith only [energy_mean P hr hs hb,moves_mean P hr hs hb ht]

end Mott.Wind.Exchange
