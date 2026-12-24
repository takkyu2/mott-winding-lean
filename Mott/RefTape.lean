module

public import Mott.Reference

/-! # Reference propagation through a layer, uniform in the mesh -/

@[expose] public section
noncomputable section

open Classical Finset Matrix
namespace Mott
variable {S : Type} [Fintype S] [DecidableEq S] {K n : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {h t : ℝ}

def refMicro (K : ℕ) [NeZero K] (A : Finset S) (B : Matrix S S ℝ) (h t : ℝ) :
    Record S (Draw S K) :=
  ⟨input, arrive, fun z => ∏ a, refSite A B h t a (z a)⟩

def refStrip (K : ℕ) [NeZero K] (n : ℕ) (A : Finset S) (B : Matrix S S ℝ) (h t : ℝ) :
    Record S (Tape S K n) := (refMicro K A B h t).block n

theorem refMicro_nonneg {A : Finset S} (hp : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (z : Draw S K) :
    0 ≤ (refMicro K A B h t).wt z :=
  prod_nonneg fun _ _ => refSite_nonneg hp ht _ _

theorem refStrip_nonneg {A : Finset S} (hp : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (z : Tape S K n) :
    0 ≤ (refStrip K n A B h t).wt z :=
  Record.wt_nonneg (refMicro_nonneg hp ht) z

/-- Depends on total particle number and the selected volume only. -/
def allowance (A : Finset S) (w : ℝ) (u : S → ℕ) : ℝ :=
  Real.exp (w * (A.card + (Fintype.card S : ℝ) - ∑ a, (u a : ℝ)) / 256)

theorem allowance_local (A : Finset S) (t : ℝ) (u : S → ℕ) :
    allowance A t u =
    ∏ a, Real.exp (t * ((if a ∈ A then 1 else 0) + 1 - (u a : ℝ)) / 256) := by
  rw [← Real.exp_sum, ← sum_div, ← mul_sum, sum_sub_distrib, sum_add_distrib]
  simp [allowance]

theorem refMicro_sum (A : Finset S) (hp : ∀ x y, 0 ≤ B x y) (hb : ∀ x, ∑ y, B x y ≤ 1 / 256)
    (ht : 0 ≤ t) (hh : |h| ≤ 3 / 8) (u : S → ℕ) :
    (∑ z : Draw S K, if input z = u then (refMicro K A B h t).wt z else 0) ≤
      allowance A t u := by
  let f := fun (a : S) (d : Row S K) => if d.1.val = u a then refSite A B h t a d else 0
  have eq (z : Draw S K) : (if input z = u then (refMicro K A B h t).wt z else 0) =
      ∏ a, f a (z a) := by
    simp only [f, prod_ite_zero, true_implies, mem_univ, funext_iff, refMicro, input]
  simp_rw [eq]
  rw [← Fintype.prod_sum f, allowance_local]
  apply prod_le_prod₀
  · intro a _
    exact sum_nonneg fun z _ => by
      dsimp [f]; split
      · exact refSite_nonneg hp ht a z
      · exact le_rfl
  · exact fun a _ => refSite_sum A hp hb ht hh a (u a)

omit [NeZero K] in
theorem allowance_transfer {u : S → ℕ} {z : Draw S K} (hu : input z = u)
    (A : Finset S) (t : ℝ) : allowance A t (arrive z) = allowance A t u := by
  simp only [allowance, ← Nat.cast_sum, conserve_draw, hu]

theorem refStrip_sum (A : Finset S) (hp : ∀ x y, 0 ≤ B x y) (hb : ∀ x, ∑ y, B x y ≤ 1 / 256)
    (ht : 0 ≤ t) (hh : |h| ≤ 3 / 8) (u : S → ℕ) :
    (∑ z : Tape S K n, if input (z 0) = u then (refStrip K n A B h t).wt z else 0) ≤
      allowance A (((n+1 : ℕ) : ℝ) * t) u := by
  induction n generalizing u with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Draw S K)).symm.sum_comp]
    simpa [refStrip, Record.block, Record.Match] using refMicro_sum (K := K) A hp hb ht hh u
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+2) => Draw S K)).sum_comp, Fintype.sum_prod_type]
    have hadd : allowance A (((n+1+1 : ℕ) : ℝ) * t) u =
        allowance A t u * allowance A (((n+1 : ℕ) : ℝ) * t) u := by
      rw [allowance, allowance, allowance, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hadd]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (refMicro_sum (K := K) A hp hb ht hh u)
      (Real.exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun z _ => ?_
    by_cases hu : input z = u
    · rw [ite_eq_left hu, ← allowance_transfer hu]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (arrive z))
        (refMicro_nonneg hp ht z))
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun y _ => by
        change (if input ((Fin.cons z y : Tape S K (n+1)) 0) = u then
          ((refMicro K A B h t).block (n+1)).wt (Fin.cons z y) else 0) = _
        rw [Fin.cons_zero, ite_eq_left hu, Record.wt_cons]
        by_cases e : arrive z = input (y 0) <;>
          simp [refStrip, Record.block, refMicro, e, eq_comm (a := input (y 0))])
    · simp [hu]

end Mott
