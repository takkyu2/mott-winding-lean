module

public import Winding.FrozenJoint

/-! # Exact squared cost of changing the set of free switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Coins ι)
  (u w : Toss ι → ℝ) {J K F : Finset ι} {d : ℝ} {x : Toss ι}

open Level

def bill (d : ℝ) (J K : Finset ι) :=
  C.law.eval (fun a => w a * (pulse C u w d K a - pulse C u w d J a)^2)

def offset (d : ℝ) (J K : Finset ι) :=
  C.law.eval (fun a => u a * (post C u w d K a - post C u w d J a)^2)

def limitPrice (d : ℝ) (J : Finset ι) := potential C u (joint u w d) J

theorem bill_split (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, 0 ≤ w a) (hd : 0 < d)
    (J K : Finset ι) :
    offset C u w d J K + bill C u w d J K = spent C u (joint u w d) J K := by
  rw [offset,bill,spent,← Weighted.eval_add]
  refine C.law.eval_congr fun a _ => ?_
  change _ = joint u w d a * (post C u w d K a - post C u w d J a)^2
  rw [joint,add_mul,post_eq C u w hu hw hd,post_eq C u w hu hw hd,← mul_sub,mul_pow,
    Real.sq_sqrt hd.le]
  field_simp

theorem bill_balance (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, 0 ≤ w a) (hd : 0 < d)
    (hk : K ⊆ J) :
    offset C u w d J K + bill C u w d J K =
      limitPrice C u w d K - limitPrice C u w d J := by
  rw [bill_split C u w hu hw hd,spent_eq C u _ hu (joint_ge u w hw hd) hk]
  rfl

theorem bill_chain (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, 0 ≤ w a) (hd : 0 < d)
    {s : ℕ → Finset ι} (hs : ∀ n, s (n+1) ⊆ s n) (n : ℕ) :
    ∑ k ∈ range n, bill C u w d (s k) (s (k+1)) ≤ C.law.eval u := by
  have h (k : ℕ) :
      bill C u w d (s k) (s (k+1)) ≤
        limitPrice C u w d (s (k+1)) - limitPrice C u w d (s k) := by
    rw [← bill_balance C u w hu hw hd (hs k)]
    exact le_add_of_nonneg_left (C.law.eval_nonneg fun x _ => mul_nonneg (hu x) (sq_nonneg _))
  have hk : s n ⊆ s 0 := by
    induction n with
    | zero => exact subset_rfl
    | succ k ih => exact (hs k).trans ih
  refine (sum_le_sum (s := range n) fun k _ => h k).trans ?_
  rw [sum_range_sub (fun k => limitPrice C u w d (s k)),limitPrice,limitPrice,
    ← spent_eq C u _ hu (joint_ge u w hw hd) hk]
  exact spent_budget C u _ hu (joint_ge u w hw hd) hk

end Mott.Wind.Freeze
