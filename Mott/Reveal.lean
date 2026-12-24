module

public import Mott.Reading

/-! # Successive revelation in one common order
For each path multiply likelihoods on the coordinates it did not read.
The expectation of this product restricted to acceptance can only decrease. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]

namespace Reading
variable {J : Type} [Fintype ι] (C : Coins ι) (R : Reading ι J)
  {S : Finset ι} {i : ι} {j : J} {x y : Toss ι}

variable {W : J → Toss ι → ℝ}

structure Credit (S : Finset ι) (W : J → Toss ι → ℝ) : Prop where
  nn : ∀ j ∈ R.pins, ∀ x, 0 ≤ W j x
  pos : ∀ j ∈ R.pins, ∀ x, R.success x → 0 < W j x
  budget : ∀ j ∈ R.pins, C.law.eval (W j) ≤ C.law.event (R.accept j)
  untouched : ∀ i ∈ S, ∀ j ∈ R.pins, ∀ x y, Apart {i} x y → j ∉ R.read i x → W j x = W j y

def initialCredit (j : J) (x : Toss ι) := flag (R.accept j x)

theorem initial_credit : R.Credit C univ R.initialCredit := by
  refine ⟨fun _ _ _ => flag_nonneg _,?_,fun _ _ => le_rfl,?_⟩
  · intro j hj x hx
    rw [initialCredit,flag_one (hx j hj)]
    exact zero_lt_one
  intro i _ j hj x y he hn
  exact congrArg flag (propext (R.unused i x y he j hj hn).1)

def advance (S : Finset ι) (i : ι) (W : J → Toss ι → ℝ) (j : J) (x : Toss ι) : ℝ :=
  if j ∈ R.read i x then W j x else W j x * R.ratio C i S x

theorem update_avg (hc : R.Credit C (insert i S) W) (hj : j ∈ R.pins) :
    C.law.eval (R.advance C S i W j) ≤ C.law.eval (W j) := by
  rw [← C.avg_integral {i} (R.advance _ _ _ _ _),← C.avg_integral {i} (W j)]
  refine C.law.eval_mono fun x _ => ?_
  by_cases he : j ∈ R.read i x
  · apply le_of_eq
    refine C.law.eval_congr fun y _ => ?_
    rw [advance, ← R.stable i _ _ (mix_apart {i} x y),ite_eq_left he]
  have hh (y) : W j (mix {i} x y) = W j x :=
    (hc.untouched i (mem_insert_self _ _) j hj x _ (mix_apart _ _ _) he).symm
  have hl : C.avg {i} (R.advance C S i W j) x =
      W j x * C.avg {i} (R.ratio C i S) x := by
    unfold Coins.avg
    rw [← Weighted.eval_mul]
    refine C.law.eval_congr fun y _ => ?_
    rw [advance,← R.stable i _ _ (mix_apart {i} x y),ite_eq_right he,hh]
  have hr : C.avg {i} (W j) x = W j x := by
    simp only [Coins.avg,hh,Weighted.eval_const,C.total,mul_one]
  rw [hl,hr]
  exact mul_le_of_le_one_right (hc.nn j hj x) (C.density_avg _ _ _)

theorem update_credit (hc : R.Credit C (insert i S) W) :
    R.Credit C S (R.advance C S i W) := by
  refine ⟨?_,?_,fun j hj => (R.update_avg C hc hj).trans (hc.budget _ hj),?_⟩
  · intro j hj x
    unfold advance; split
    · exact hc.nn j hj x
    exact mul_nonneg (hc.nn j hj x) (C.density_nonneg (C.avg_nonneg _ R.good_nonneg) _ _)
  · intro j hj x hx
    unfold advance; split
    · exact hc.pos j hj x hx
    exact mul_pos (hc.pos j hj x hx) (R.ratio_pos C i S hx)
  · intro k hk j hj x y he hn
    have hu := hc.untouched k (mem_insert_of_mem hk) j hj x y he hn
    have hr := R.ratio_ignore C i S x y (fun a ha => he a
      (by rw [mem_singleton]; exact fun e => ha (e.symm ▸ hk)))
    simp only [advance,hu,hr,(R.unused k x y he j hj hn).2 i]

theorem log_advance (hc : R.Credit C (insert i S) W) (hx : R.success x) :
    ∑ j ∈ R.pins, Real.log (R.advance C S i W j x) =
    (∑ j ∈ R.pins, Real.log (W j x)) +
      ((R.pins.card : ℝ) - (R.read i x).card) * Real.log (R.ratio C i S x) := by
  let l := Real.log (R.ratio C i S x)
  have he (j) (hj : j ∈ R.pins) : Real.log (R.advance C S i W j x) =
      Real.log (W j x) + (l - if j ∈ R.read i x then l else 0) := by
    by_cases hh : j ∈ R.read i x
    · rw [advance,ite_eq_left hh,ite_eq_left hh,sub_self,add_zero]
    rw [advance,ite_eq_right hh,ite_eq_right hh,sub_zero,
      Real.log_mul (hc.pos _ hj _ hx).ne' (R.ratio_pos C _ _ hx).ne']
  rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (R.inside _ _),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sub_mul]

def info (S : Finset ι) (W : J → Toss ι → ℝ) :=
  C.law.eval fun x => R.good x * ((∑ j ∈ R.pins, Real.log (W j x)) -
    ((R.pins.card : ℝ) - 4) * Real.log (C.avg S R.good x))

theorem info_mono (hc : R.Credit C (insert i S) W) :
    R.info C (insert i S) W ≤ R.info C S (R.advance C S i W) := by
  have he := R.ratio_ineq C i S
  refine le_of_sub_nonneg (he.trans_eq ?_)
  rw [info,info,← Weighted.eval_sub]
  refine C.law.eval_congr fun x _ => ?_
  by_cases hx : R.success x
  · rw [R.log_advance C hc hx,R.ratio_log C i S hx,spare]; ring
  simp only [R.good_zero hx,zero_mul,sub_self]

theorem reveal (S : Finset ι) (hc : R.Credit C S W) :
    ∃ U : J → Toss ι → ℝ, R.Credit C ∅ U ∧ R.info C S W ≤ R.info C ∅ U := by
  induction S using Finset.induction_on generalizing W with
  | empty => exact ⟨W,hc,le_rfl⟩
  | @insert i S _ ih =>
    obtain ⟨U,hU,hb⟩ := ih (R.update_credit C hc)
    exact ⟨U,hU,(R.info_mono C hc).trans hb⟩

end Reading
end Mott
