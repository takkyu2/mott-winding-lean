module

public import Winding.DetMean

/-! # Determinant under averaging over independent two-way gates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Function
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
variable (D : Switches ι α) (w : α → ℝ) {i : ι} {u v : α} {S : Finset ι}

def meanTrans (S : Finset ι) (c : Toss ι) : Matrix α α ℝ :=
  Matrix.of fun x y => (fair ι).avg S (fun a => transition (D.run a) w x y) c

omit [Fintype α] [Fintype ι] in
theorem off_cols (hg : D.Gate i u v) {a b : Toss ι} (ha : Apart {i} a b)
    (hn : a i ≠ b i) (x y : α) (hu : y ≠ u) (hv : y ≠ v) :
    transition (D.run b) w x y = transition (D.run a) w x y := by
  by_cases hl : x = D.left i
  · subst x
    simp only [transition,of_apply,hg.left]
    cases h : a i <;> cases h' : b i <;> simp [hu.symm,hv.symm]
  by_cases hr : x = D.right i
  · subst x
    simp only [transition,of_apply,hg.right]
    cases h : a i <;> cases h' : b i <;> simp [hu.symm,hv.symm]
  simp only [transition,of_apply,(D.toggle i a b ha hn).other x hl hr]

omit [Fintype α] [Fintype ι] in
theorem fixed_pair_sum (hg : D.Gate i u v) {a b : Toss ι} (ha : Apart {i} a b)
    (hn : a i ≠ b i) (x : α) :
    transition (D.run b) w x u + transition (D.run b) w x v =
      transition (D.run a) w x u + transition (D.run a) w x v := by
  by_cases hl : x = D.left i
  · subst x
    simp only [transition,of_apply,hg.left]
    cases h : a i <;> cases h' : b i <;> simp [eq_comm] <;> split_ifs <;> ring
  by_cases hr : x = D.right i
  · subst x
    simp only [transition,of_apply,hg.right]
    cases h : a i <;> cases h' : b i <;> simp [eq_comm] <;> split_ifs <;> ring
  simp only [transition,of_apply,(D.toggle i a b ha hn).other x hl hr]

omit [Fintype α] [Fintype ι] in
theorem mixed_flip (hi : i ∉ S) (a c : Toss ι) :
    Apart {i} (mix S (update c i false) a) (mix S (update c i true) a) ∧
      (mix S (update c i false) a) i ≠ (mix S (update c i true) a) i := by
  refine ⟨fun j hj => ?_,by simp [mix,hi]⟩
  have hn := mt mem_singleton.mpr hj
  simp [mix,hn]

theorem det_avg (hb : D.Built) (S : Finset ι) (c : Toss ι) :
    (fair ι).avg S (fun a => factors (D.run a) w) c = (meanTrans D w S c).det := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    rw [Coins.avg_empty,← det_transition]
    congr 1
    ext x y
    simp only [meanTrans,of_apply,Coins.avg_empty]
  | @insert i S hi ih =>
    rw [fair_one,ih,ih]
    symm
    obtain ⟨u,v,hg⟩ := hb.pair i
    have hn : u ≠ v := by
      intro he
      have hh := (D.run c).injective.ne (hb.separate i i)
      exact hh (by rw [hg.left,hg.right,he])
    refine det_midpoint hn ?_ ?_ ?_
    · intro x y hy hy'
      exact Weighted.eval_congr _ fun a _ => off_cols D w hg
        (mixed_flip hi a c).1 (mixed_flip hi a c).2 _ _ hy hy'
    · intro x
      simp only [meanTrans,of_apply,Coins.avg,← Weighted.eval_add]
      exact Weighted.eval_congr _ fun a _ => fixed_pair_sum D w hg
        (mixed_flip hi a c).1 (mixed_flip hi a c).2 _
    intro x y
    exact fair_one i S (fun a => transition (D.run a) w x y) c

end Mott.Wind.Probe
