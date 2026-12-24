module

public import Mott.MarkStep
public import Mott.StationaryTest

/-! # Exponential tilting of the number of displaced labels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} {A C : LabelKernel S p}
  {B : Matrix S S ℝ} {h t : ℝ}
variable {q : LabelKernel S p} {J : ℕ}

def displaced (p : ℕ) (S : Type) : LabelKernel S p :=
  Matrix.of fun x y => ∑ i, flag (x i ≠ y i)

omit [Fintype S] [DecidableEq S] in
theorem displaced_anon (S : Type) (p : ℕ) : Anonymous (displaced p S) :=
  fun x y σ => Equiv.sum_comp σ (fun i => flag (x i ≠ y i))

theorem displaced_exp (p : ℕ) (h t : ℝ) (hb : ∀ x, B x x = 0)
    (x y : Config S p) :
    slice p h B t x y * Real.exp (displaced p S x y) = slice p h (Real.exp 1 • B) t x y := by
  rw [slice_apply,slice_apply,parallelStep,parallelStep,of_apply,of_apply,
    displaced,of_apply,Real.exp_sum,mul_assoc,← prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases hi : x i = y i
  · simp [flag,hi,hb]
  simp [flag,hi]; ring

theorem opening_exp {A' : LabelKernel S p}
    (ha : ∀ x y, 0 ≤ A x y) (hc : ∀ x y, 0 ≤ C x y)
    (he : Anonymous A') (hf : Anonymous C) (hq : ∀ x y, A x y * Real.exp (q x y) = A' x y) :
    (opening T ha hc).eval (fun z => Real.exp (Steps.tally q z)) = symTrace (A'^T*C) := by
  rw [symTrace_slot ((he.pow T).mul hf)]
  simp only [Weighted.eval,opening,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun σ _ => ?_
  rw [wire,← Steps.sum_suffix,sum_div]
  refine sum_congr rfl fun v _ => ?_
  simp only [div_mul_eq_mul_div,Steps.tally,Real.exp_sum]
  rw [mul_right_comm]
  simp only [Steps.weight,Steps.read,← prod_mul_distrib,hq]

theorem Weighted.eval_le_of_exp {Ω : Type} (P : Weighted Ω) {f : Ω → ℝ} {a : ℝ}
    (h : P.eval (fun z => Real.exp (f z)) ≤ Real.exp a * P.total) :
    P.eval f ≤ a * P.total := by
  have hu : P.eval (fun z => f z - a + 1) ≤ P.total := by
    refine (P.eval_mono (g := fun z => Real.exp (f z - a))
      (fun z _ => Real.add_one_le_exp _)).trans ?_
    simp only [sub_eq_add_neg,Real.exp_add,Weighted.eval_right,Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (Real.exp a)⁻¹)).trans_eq (by
      rw [mul_comm _ P.total,mul_assoc,mul_inv_cancel₀ (Real.exp_pos a).ne',mul_one])
  rw [P.eval_add,P.eval_sub,P.eval_const,P.eval_const] at hu
  linarith

theorem tally_bound {A' : LabelKernel S p} {a : ℝ} (ha : ∀ x y, 0 ≤ A x y)
    (he : Anonymous A) (he' : Anonymous A') (hq : Anonymous q)
    (hm : ∀ x y, A x y * Real.exp (q x y) = A' x y)
    (ht : T ≤ J) (hj : 0 < J) (hz : 0 < symTrace (A^J))
    (hl : symTrace (A'^J) ≤ Real.exp a * symTrace (A^J)) :
    (opening T ha (entries_pow_nonneg ha (J-T))).unit.eval (Steps.tally q) ≤
      T * a / J := by
  have hp (n : ℕ) (hn : n ≤ J) :
      (opening n ha (entries_pow_nonneg ha (J-n))).total = symTrace (A^J) := by
    rw [opening_total ha _ (entries_pow_nonneg ha J)
      (by rw [← pow_add,Nat.add_sub_of_le hn]),tips_total _ (he.pow _)]
  have hu : (opening J ha (entries_pow_nonneg ha (J-J))).eval (Steps.tally q) ≤
      a * symTrace (A^J) := by
    rw [← hp J le_rfl]
    apply Weighted.eval_le_of_exp
    rw [opening_exp ha _ he' (he.pow _) hm,hp J le_rfl,Nat.sub_self,pow_zero,mul_one]
    exact hl
  rw [opening_tally ha he hq le_rfl] at hu
  rw [Weighted.unit_eval,hp T ht,opening_tally ha he hq ht]
  rw [div_le_div_iff₀ hz (by positivity)]
  convert mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) T) using 1 <;> ring

end Mott
