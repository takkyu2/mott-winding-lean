module

public import Mott.Ineligible
public import Mott.TotalHops
public import Mott.Threshold

/-! # The occupation and return permutation law at one cut and its path openings -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}

structure MeshLaw (p J : ℕ) (B : Matrix S S ℝ) (h t : ℝ) : Prop where
  filling : p = Fintype.card S
  positive : 0 < t
  span : 1 ≤ t*J
  offset : |h| ≤ 3/8
  rate : ∀ x y, 0 ≤ B x y
  diag : ∀ x, B x x = 0
  rows : ∀ x, ∑ y, B x y ≤ 6

namespace MeshLaw
variable (P : MeshLaw p J B h t)

include P in
theorem pos (n : ℕ) (x y : Config S p) : 0 ≤ (slice p h B t ^ n) x y :=
  entries_pow_nonneg (slice_nonneg h P.rate P.positive.le) _ x y

def law : Weighted (Tip S p) := (tips (P.pos J)).unit

def strip (T : ℕ) : Weighted (Strip S p T) :=
  (opening T (slice_nonneg h P.rate P.positive.le) (P.pos (J-T))).unit

theorem mass : 0 < (tips (P.pos J)).total := by
  rw [tips_total _ ((slice_anonymous _ _ _ _).pow _)]
  exact zero_lt_one.trans_le (slot_floor P.filling P.rate P.positive.le h J)

theorem total : P.law.total = 1 := Weighted.unit_total _ P.mass

theorem strip_mass (ht : T ≤ J) : (P.strip T).total = 1 := by
  apply Weighted.unit_total
  rw [opening_total _ _ (P.pos J) (by rw [← pow_add,Nat.add_sub_of_le ht])]
  exact P.mass

theorem strip_eval (ht : T ≤ J) (F : Tip S p → ℝ) :
    (P.strip T).eval (fun z => F z.1) = P.law.eval F :=
  opening_unit (slice_nonneg h P.rate P.positive.le) (P.pos (J-T)) (P.pos J) (by rw [← pow_add,Nat.add_sub_of_le ht]) F

theorem spent {ι : Type} [Fintype ι] {F : ι → Parcel S}
    (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region) (ht : T ≤ J) :
    (P.strip T).eval (fun z => ∑ i, (F i).loss t z) ≤ (hopCost+1)*t*T*p := by
  simp only [Parcel.loss,sum_add_distrib,Weighted.eval_add]
  have he := hops_mean P.filling P.offset P.rate P.diag P.positive.le P.rows ht P.span
  have hu : (P.strip T).eval (fun z => ∑ i, (F i).churn z) ≤ hopCost*t*T*p :=
    ((P.strip T).eval_mono fun z _ => Parcel.churn_le ha z).trans he
  have hv : (P.strip T).eval (fun z => ∑ i, (F i).load t z) ≤ t*T*p :=
    (P.strip T).eval_upper (P.strip_mass ht) fun z _ => Parcel.load_le ha P.positive.le z
  linarith

end MeshLaw
end Mott
