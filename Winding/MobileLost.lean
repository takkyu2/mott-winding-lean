module

public import Winding.MobileExtra

/-! # The energy of the internal gates removed from a closed support -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
  {M S V : Finset ι} {U : Finset α} {d : ℝ}
def lost (S : Finset ι) (h : M → ℝ) :=
  ∑ j : M, flag (j.val ∉ S) * h j ^ 2

omit [Fintype ι] [DecidableEq ι] in
theorem lost_nonneg (S : Finset ι) (h : M → ℝ) : 0 ≤ lost S h :=
  sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (sq_nonneg _)

omit [Fintype ι] in
theorem lost_diff (S : Finset ι) (x y : M → ℝ) :
    lost S x ≤ 2 * (norm2 (x - y) + lost S y) := by
  rw [lost,norm2,lost,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Pi.sub_apply]
  by_cases h : j.val ∉ S
  · rw [flag_one h]
    linarith only [sq_nonneg (x j - 2*y j)]
  rw [flag_zero h,zero_mul,zero_mul,add_zero]
  positivity

theorem lost_eq (hb : D.Built) (hs : sealed (D.run a) U)
    (hl : live D U p M a) (S : Finset ι) :
    lost S (voltageGap (circuit D M a) q p U) =
      dropHeat D q U p (M ∩ gates D U) S a := by
  let E := circuit D M a
  have he : (∑ j ∈ gates E U, flag (j.val ∉ S) * coef D q U p M a j.val ^ 2) =
      ∑ i ∈ M ∩ gates D U, flag (i ∉ S) * coef D q U p M a i ^ 2 :=
    gates_sum D M a U (fun i => flag (i ∉ S) * coef D q U p M a i ^ 2)
  refine Eq.trans ?_ (he.trans ?_)
  · rw [lost]
    refine Eq.trans ?_ ((sum_subset (subset_univ (gates E U)) (f := fun j =>
      flag (j.val ∉ S) * voltageGap E q p U j ^ 2) (by
        intro j _ hj; simp [voltageGap,Probe.extend,hj])).symm.trans ?_)
    · rfl
    exact sum_congr rfl fun j hj => by
      rw [voltageGap,Probe.extend,ite_eq_left hj,coef,dite_eq_left j.property]
  rw [dropHeat,sdiff_eq_filter,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [restrict_coef D q hb hs hl hi]
  simp [flag,ite_mul]

theorem price_eq (hb : D.Built) (hs : sealed (D.run a) U)
    (hl : live D U p M a) (S : Finset ι) (hL : 0 < L) :
    Freeze.price D q U p (M ∩ gates D U) S L a =
      160 * lost S (bounded L (voltageGap (circuit D M a) q p U)) := by
  rw [Freeze.price,heat_power D q hb hs hl,← lost_eq D q hb hs hl]
  simp only [lost,bounded,div_pow,scale_sq hL,powerAt,mul_sum]
  exact sum_congr rfl fun i _ => by ring

end Mott.Wind.Mobile
