module

public import Mott.SwapDrift

/-! # Long-cycle observables restricted to single occupancy at the initial cut -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Parcel S} {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Parcel S}
variable {q : Tip S p} {x y : S}

namespace Tip
def Seen (q : Tip S p) (x : S) := number q.1 x = 1

def member (q : Tip S p) (k : ℕ) (x : S) :=
  flag (q.Seen x ∧ Long k q.2 (resident q.1 x))

def coupled (q : Tip S p) (k : ℕ) (x y : S) :=
  flag (q.Seen x ∧ q.Seen y ∧ Long k q.2 (resident q.1 x) ∧
    q.2.SameCycle (resident q.1 x) (resident q.1 y))

def band (q : Tip S p) (k : ℕ) (x : S) := flag (q.Seen x ∧ Border k q.2 (resident q.1 x))

def brief (q : Tip S p) (k : ℕ) (x y : S) :=
  flag (q.Seen x ∧ q.Seen y ∧ Short q.2 k (resident q.1 x) (resident q.1 y))

def defect (q : Tip S p) (k : ℕ) (x y : S) :=
  2*q.coupled k x y - q.member k x*q.member k y

def faults (q : Tip S p) (k : ℕ) (x y : S) :=
  q.band k x + q.band k y + q.brief k x y + q.brief k y x

omit [DecidableEq S] in
theorem faults_nonneg (q : Tip S p) (k : ℕ) (x y : S) : 0 ≤ q.faults k x y :=
  add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _))
    (flag_nonneg _)

omit [DecidableEq S] in
theorem member_le (q : Tip S p) (k : ℕ) (x : S) : q.member k x ≤ 1 :=
  (flag_unit _).2

omit [DecidableEq S] in
theorem member_mono (q : Tip S p) (h : m ≤ k) (x : S) : q.member k x ≤ q.member m x :=
  flag_mono fun e => ⟨e.1,long_mono e.2 h⟩

omit [DecidableEq S] in
theorem coupled_symm (q : Tip S p) (k : ℕ) (x y : S) :
    q.coupled k x y = q.coupled k y x := by
  refine congrArg flag (propext ⟨?_,?_⟩)
  · exact fun ⟨h,l,t,e⟩ => ⟨l,h,(long_same e).mp t,e.symm⟩
  exact fun ⟨h,l,t,e⟩ => ⟨l,h,(long_same e).mp t,e.symm⟩

omit [DecidableEq S] in
theorem defect_symm (q : Tip S p) (k : ℕ) (x y : S) :
    q.defect k x y = q.defect k y x := by rw [defect,defect,coupled_symm,mul_comm (q.member _ _)]

omit [DecidableEq S] in
theorem defect_of_seen (hx : q.Seen x) (hy : q.Seen y) :
    q.defect k x y = relation k q.2 (resident q.1 x) (resident q.1 y) := by
  simp only [defect,coupled,member,hx,hy,true_and,relation]

omit [DecidableEq S] in
theorem defect_of_not (h : ¬ (q.Seen x ∧ q.Seen y)) : q.defect k x y = 0 := by
  by_cases hx : q.Seen x
  · simp [defect,coupled,member,flag,show ¬q.Seen y from fun h' => h ⟨hx,h'⟩]
  simp [defect,coupled,member,flag,hx]

end Tip

omit [DecidableEq S] in
theorem Parcel.delta_error (D : Parcel S) (k : ℕ) (q : Tip S p) :
    |q.defect k D.left D.right - D.delta k q| ≤ 2*q.faults k D.left D.right := by
  by_cases he : q.Seen D.left ∧ q.Seen D.right
  · have ho : D.op q.1 = swap (resident q.1 D.left) (resident q.1 D.right) := by
      by_cases h : D.left = D.right
      · simp [op,h,Active]; rfl
      exact ite_eq_left (show D.Active q.1 from ⟨he.1,he.2,h⟩)
    rw [abs_sub_comm,Tip.defect_of_seen he.1 he.2]
    simp only [delta,act,ho,Tip.faults,Tip.band,Tip.brief,he.1,he.2,true_and]
    exact relation_error k q.2 _ _
  rw [Tip.defect_of_not he,delta_zero (fun h => he ⟨h.1,h.2.1⟩),sub_self,abs_zero]
  exact mul_nonneg zero_le_two (Tip.faults_nonneg _ _ _ _)

end Mott
