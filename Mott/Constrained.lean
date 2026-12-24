module

public import Mott.Series

/-! # Summing over jump times in a confined single-particle path -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Steps

variable {S U : Type} {p T : ℕ}
variable [Fintype S] [DecidableEq S] {B : Matrix S S ℝ} {t r : ℝ}
  {D : Finset S} {x y : S} {a c : ℕ}

def hop (B : Matrix S S ℝ) (t : ℝ) := Matrix.of (leg B t)

def restrictTo (D : Finset S) (B : Matrix S S ℝ) (t : ℝ) := Matrix.of fun x y =>
  if y ∈ D then leg B t x y else 0

def tracks (T : ℕ) (D : Finset S) (x y : S) :=
  univ.filter (fun v : Fin T → S => (∀ i, v i ∈ D) ∧ finish x v = y)

@[simp] theorem mem_tracks {v : Fin T → S} :
    v ∈ tracks T D x y ↔ (∀ i, v i ∈ D) ∧ finish x v = y := by simp [tracks]

theorem track_sum (T : ℕ) (D : Finset S) (B : Matrix S S ℝ) (t : ℝ) (x y : S) :
    ∑ v ∈ tracks T D x y, weight (hop B t) x v = (restrictTo D B t ^ T) x y := by
  rw [← sum_end,tracks,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : ∀ i, v i ∈ D
  · simp [hv,weight,restrictTo,hop]
  obtain ⟨i,hi⟩ := not_forall.mp hv
  rw [ite_eq_right (fun h => hi (h.1 i)),weight,prod_eq_zero (mem_univ i) (by
    simp [restrictTo,hi]),zero_mul]

omit [Fintype S] in
theorem restrict_nonneg (D : Finset S) (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (x y : S) : 0 ≤ restrictTo D B t x y := by
  rw [restrictTo,of_apply]
  split
  · exact leg_nonneg hb ht _ _
  exact le_rfl

theorem wait_le {A : Matrix S S ℝ} (ha : ∀ x y, 0 ≤ A x y) (hx : 1 ≤ A x x)
    (T : ℕ) : 1 ≤ (A^T) x x := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ,Matrix.mul_apply]
    refine le_trans ?_ (single_le_sum
      (fun i _ => mul_nonneg (entries_pow_nonneg ha T x i) (ha i x)) (mem_univ x))
    exact one_le_mul_of_one_le_of_one_le ih hx

theorem one_hop {A : Matrix S S ℝ} (ha : ∀ x y, 0 ≤ A x y)
    (hx : 1 ≤ A x x) (hy : 1 ≤ A y y) (hn : x ≠ y)
    (T : ℕ) : T * A x y ≤ (A^T) x y := by
  induction T with
  | zero => simp [hn]
  | succ T ih =>
    rw [pow_succ,Matrix.mul_apply]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ({x,y} : Finset S))
      (fun i _ _ => mul_nonneg (entries_pow_nonneg ha T x i) (ha i y)))
    rw [sum_pair hn,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add (le_mul_of_one_le_left (ha x y) (wait_le ha hx T))
      (ih.trans (le_mul_of_one_le_right (entries_pow_nonneg ha _ _ _) hy))

inductive Access (D : Finset S) (B : Matrix S S ℝ) (r : ℝ) : ℕ → S → S → Prop
  | stay {x : S} (hx : x ∈ D) (a : ℕ) : Access D B r a x x
  | step {x y z : S} {a : ℕ} (hx : x ∈ D) (hne : x ≠ z) (hr : r ≤ B x z)
      (h : Access D B r a z y) : Access D B r (a+1) x y

omit [Fintype S] [DecidableEq S] in
theorem Access.left (h : Access D B r a x y) : x ∈ D := by cases h <;> assumption

theorem Access.lower (h : Access D B r a x y) (hb : ∀ x y, 0 ≤ B x y)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hc : c*t*r ≤ 1) :
    (c*t*r)^a ≤ (restrictTo D B t ^ (a*c)) x y := by
  let A := restrictTo D B t
  have ha := restrict_nonneg D hb ht
  have hu (w : S) (hw : w ∈ D) : 1 ≤ A w w := by
    simp only [A,restrictTo,of_apply,ite_eq_left hw,leg,ite_true,le_add_iff_nonneg_right]
    exact mul_nonneg ht (hb _ _)
  induction h with
  | stay hx a =>
    exact (pow_le_one₀ (by positivity) hc).trans (wait_le ha (hu _ hx) _)
  | @step x y z a hx hn hz hh ih =>
    rw [pow_succ',Nat.succ_mul,add_comm (a*c),pow_add,Matrix.mul_apply]
    refine le_trans ?_ (single_le_sum (fun i _ =>
      mul_nonneg (entries_pow_nonneg ha c x i)
        (entries_pow_nonneg ha (a*c) i y)) (mem_univ z))
    refine mul_le_mul ?_ ih (by positivity) (entries_pow_nonneg ha _ _ _)
    refine le_trans ?_ (one_hop ha (hu _ hx) (hu _ hh.left) hn c)
    rw [restrictTo,of_apply,ite_eq_left hh.left,leg,ite_eq_right hn,zero_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (by positivity)

end Mott.Steps
