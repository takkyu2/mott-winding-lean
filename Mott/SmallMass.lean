module

public import Mott.Uniform

/-! # Averaged single-occupancy masses and two thresholds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] {p : ℕ} [NeZero p] {k m : ℕ}
  {A B C : Weighted S} {x y : S} {q : Tip S p}

namespace Tip

def density (q : Tip S p) (k : ℕ) (A : Weighted S) := A.eval (q.member k)
def cross (q : Tip S p) (k : ℕ) (A B : Weighted S) :=
  A.eval fun x => B.eval (q.coupled k x)
def early (q : Tip S p) (k : ℕ) (A B : Weighted S) :=
  A.eval fun x => B.eval (q.brief k x)
def margin (q : Tip S p) (k : ℕ) (A : Weighted S) := A.eval (q.band k)

def gap (q : Tip S p) (k : ℕ) (A B : Weighted S) :=
  2*q.cross k A B - q.density k A * q.density k B
def budget (q : Tip S p) (k : ℕ) (A B : Weighted S) :=
  q.margin k A + q.margin k B + q.early k A B + q.early k B A

theorem cross_symm (q : Tip S p) (k : ℕ) (A B : Weighted S) :
    q.cross k A B = q.cross k B A := by
  rw [cross,cross,A.eval_swap]
  exact B.eval_congr fun y _ => A.eval_congr fun x _ => q.coupled_symm k x y

theorem density_pos (q : Tip S p) (k : ℕ) (A : Weighted S) :
    0 ≤ q.density k A := A.eval_nonneg fun _ _ => flag_nonneg _

theorem density_le (q : Tip S p) (k : ℕ) (h : A.total = 1) :
    q.density k A ≤ 1 := A.eval_upper h fun _ _ => q.member_le _ _

theorem density_mono (q : Tip S p) (h : m ≤ k) (A : Weighted S) :
    q.density k A ≤ q.density m A := A.eval_mono fun _ _ => q.member_mono h _

theorem cross_pos (q : Tip S p) (k : ℕ) (A B : Weighted S) :
    0 ≤ q.cross k A B := A.eval_nonneg fun _ _ => B.eval_nonneg fun _ _ => flag_nonneg _

theorem coupled_le (q : Tip S p) (k : ℕ) (x y : S) :
    q.coupled k x y ≤ q.member k x * q.member k y := by
  by_cases he : q.Seen x ∧ q.Seen y ∧ Long k q.2 (resident q.1 x) ∧
      q.2.SameCycle (resident q.1 x) (resident q.1 y)
  · rw [coupled,flag_one he,member,member,flag_one ⟨he.1,he.2.2.1⟩,
        flag_one ⟨he.2.1,(long_same he.2.2.2).mp he.2.2.1⟩,mul_one]
  rw [coupled,flag_zero he]
  exact mul_nonneg (flag_nonneg _) (flag_nonneg _)

theorem cross_le (q : Tip S p) (k : ℕ) (A B : Weighted S) :
    q.cross k A B ≤ q.density k A * q.density k B := by
  rw [density,density,← A.eval_right]
  refine A.eval_mono fun x _ => ?_
  rw [← B.eval_mul]
  exact B.eval_mono fun y _ => q.coupled_le _ _ _

theorem gap_eq (q : Tip S p) (k : ℕ) (A B : Weighted S) :
    A.eval (fun x => B.eval (q.defect k x)) = q.gap k A B := by
  unfold defect
  simp only [gap,cross,density,Weighted.eval_sub,Weighted.eval_mul,Weighted.eval_right]

theorem budget_eq (q : Tip S p) (k : ℕ) (ha : A.total = 1) (hb : B.total = 1) :
    A.eval (fun x => B.eval (q.faults k x)) = q.budget k A B := by
  unfold faults
  simp only [budget,margin,early,Weighted.eval_add,A.const_eval ha,B.const_eval hb]
  rw [A.eval_swap B (fun x y => q.brief k y x)]

theorem between (q : Tip S p) (m k : ℕ) (x y : S) :
    q.coupled m x y - q.coupled k x y ≤ q.brief k x y := by
  by_cases he : q.Seen x ∧ q.Seen y ∧ Long m q.2 (resident q.1 x) ∧
      q.2.SameCycle (resident q.1 x) (resident q.1 y)
  · rw [coupled,flag_one he]
    by_cases hl : Long k q.2 (resident q.1 x)
    · rw [coupled,flag_one ⟨he.1,he.2.1,hl,he.2.2.2⟩,sub_self]
      exact flag_nonneg _
    rw [brief,flag_one ⟨he.1,he.2.1,orbit_short he.2.2.2 (le_of_not_gt hl)⟩]
    exact sub_le_self _ (flag_nonneg _)
  rw [coupled,flag_zero he]
  exact (sub_le_self _ (flag_nonneg _)).trans (flag_nonneg _)

theorem cross_sub (q : Tip S p) (m k : ℕ) (A B : Weighted S) :
    q.cross m A B - q.cross k A B ≤ q.early k A B := by
  rw [cross,cross,← A.eval_sub]
  refine A.eval_mono fun x _ => ?_
  rw [← B.eval_sub]
  exact B.eval_mono fun y _ => q.between m k x y

theorem two_levels (q : Tip S p) (h : m ≤ k) (A : Weighted S) :
    (q.density m A - q.density k A)^2 ≤
      2*q.early k A A + q.gap k A A - q.gap m A A := by
  unfold gap
  nlinarith only [q.cross_sub m k A A,mul_nonneg
    (q.density_pos k A) (sub_nonneg.mpr (q.density_mono h A))]

end Tip
end Mott
