module

public import Mott.Perturb
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Cost of exposing a subfamily of potential objects, including absences -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w v : Ω → ℝ} {D E : Finset V} {A T : Finset Ω} {p q : Ω} {x : V}
  {a b δ : ℝ}


def suppress (w : Ω → ℝ) (T : Finset Ω) (p : Ω) := if p ∈ T then 0 else w p

omit [DecidableEq V] [Fintype Ω] in
theorem suppress_le (hw : ∀ p, 0 ≤ w p) (T : Finset Ω) (p : Ω) :
    suppress w T p ≤ w p := by unfold suppress; split <;> [exact hw _; rfl]

omit [DecidableEq V] [Fintype Ω] in
theorem suppress_nonneg (hw : ∀ p, 0 ≤ w p) (T : Finset Ω) (p : Ω) :
    0 ≤ suppress w T p := by unfold suppress; split <;> [exact le_rfl; exact hw _]

omit [Fintype Ω] in
@[simp] theorem suppress_empty (w : Ω → ℝ) : suppress w ∅ = w := by
  funext p; simp [suppress]

variable {F}

theorem Sparse.suppressed (h : F.Sparse w a) (T : Finset Ω) :
    F.Sparse (suppress w T) a :=
  Sparse.mono F h (suppress_nonneg h.pos T) (suppress_le h.pos T)

theorem Sparse.cost (h : F.Sparse w a) (D : Finset V) (hδ : (F.ban p).card * a ≤ δ) :
    (1-δ) * F.partition w D ≤ F.partition w (D \ F.ban p) := by
  have hv := Sparse.vacant F h D (F.ban p)
  calc
    _ ≤ Real.exp (-((F.ban p).card*a)) * F.partition w D :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-((F.ban p).card*a))])
        (F.partition_pos h.pos D).le
    _ ≤ Real.exp (-((F.ban p).card*a)) *
        (Real.exp ((F.ban p).card*a) * F.partition w (D \ F.ban p)) :=
      mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem Sparse.restore (h : F.Sparse w a) (hp : p ∈ F.objects D)
    (hδ : (F.ban p).card * a ≤ δ) (hv : ∀ q, q ≠ p → v q = w q)
    (hz : w p = 0) (hn : 0 ≤ v p) :
    (1+v p) * F.partition w D ≤ Real.exp (δ * v p) * F.partition v D := by
  have hd := (mul_nonneg (Nat.cast_nonneg _) h.scale).trans hδ
  have he := F.adjustZ hp hv
  rw [hz,sub_zero] at he
  have hh : F.partition w D ≤ F.partition v D := by
    rw [he]; exact le_add_of_nonneg_right (mul_nonneg hn (F.partition_pos h.pos _).le)
  have hl := mul_le_mul_of_nonneg_left (h.cost D hδ) hn
  have hs := mul_le_mul_of_nonneg_left hh (mul_nonneg hd hn)
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (δ * v p))
    ((F.partition_pos h.pos D).le.trans hh)
  linarith

def freeZ (w : Ω → ℝ) (T : Finset Ω) := ∏ p ∈ T, (1 + w p)

theorem Sparse.normalizer (h : F.Sparse w a) (hT : T ⊆ F.objects D)
    (hδ : ∀ p ∈ T, (F.ban p).card * a ≤ δ) :
    freeZ w T * F.partition (suppress w T) D ≤
      Real.exp (δ * ∑ p ∈ T, w p) * F.partition w D := by
  induction T using Finset.induction_on with
  | empty => simp [freeZ]
  | @insert p T hn ih =>
    have hp : p ∈ F.objects D := hT (mem_insert_self _ _)
    have hb := ih ((subset_insert p T).trans hT) (fun q hq => hδ q (mem_insert_of_mem hq))
    have hh := (h.suppressed (insert p T)).restore hp (hδ p (mem_insert_self _ _))
      (v := suppress w T) (fun q hq => by simp [suppress,hq]) (by simp [suppress])
      (suppress_nonneg h.pos T p)
    rw [show suppress w T p = w p from ite_eq_right hn] at hh
    have hz : 0 ≤ freeZ w T := prod_nonneg fun q _ => add_nonneg one_pos.le (h.pos q)
    rw [freeZ,prod_insert hn,mul_right_comm,mul_comm (_ * _) _,
      sum_insert hn,mul_add,Real.exp_add,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hh hz).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

def proposal (w : Ω → ℝ) (T : Finset Ω) (f : Finset Ω → ℝ) :=
  ∑ B ∈ T.powerset, (∏ p ∈ B, w p) * f B

omit [DecidableEq Ω] [Fintype Ω] in
theorem proposal_one (w : Ω → ℝ) (T : Finset Ω) :
    proposal w T (fun _ => 1) = freeZ w T := by
  simp only [proposal,mul_one,freeZ,add_comm (1:ℝ),prod_add_one]

end Mott.Catalogue
