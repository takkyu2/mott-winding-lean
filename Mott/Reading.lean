module

public import Mott.Likelihood

/-! # Events read along a family of switch paths
A switch used by fewer than two paths cannot change the joint event. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]


structure Reading (ι J : Type) where
  pins : Finset J
  accept : J → Toss ι → Prop
  read : ι → Toss ι → Finset J
  inside : ∀ i x, read i x ⊆ pins
  cap : ∀ i x, (read i x).card ≤ 2
  stable : ∀ i x y, Apart {i} x y → read i x = read i y
  unused : ∀ i x y, Apart {i} x y → ∀ j ∈ pins, j ∉ read i x →
    (accept j x ↔ accept j y) ∧ (∀ k, j ∈ read k x ↔ j ∈ read k y)
  single : ∀ i x y, Apart {i} x y → (read i x).card ≤ 1 →
    ((∀ j ∈ pins, accept j x) ↔ (∀ j ∈ pins, accept j y))

namespace Reading
variable {J : Type} [Fintype ι] (C : Coins ι) (R : Reading ι J)
  {S : Finset ι} {i : ι} {j : J} {x y : Toss ι}


def success (x : Toss ι) := ∀ j ∈ R.pins, R.accept j x

def good (x : Toss ι) := flag (R.success x)

def spare (i : ι) (x : Toss ι) : ℝ := 2 - (R.read i x).card

omit [DecidableEq ι] [Fintype ι] in
theorem spare_nonneg (i : ι) (x : Toss ι) : 0 ≤ R.spare i x :=
  sub_nonneg.mpr (by exact_mod_cast R.cap i x)

omit [DecidableEq ι] [Fintype ι] in
theorem spare_le (i : ι) (x : Toss ι) : R.spare i x ≤ 2 :=
  sub_le_self _ (Nat.cast_nonneg _)

omit [DecidableEq ι] [Fintype ι] in
theorem good_nonneg (x : Toss ι) : 0 ≤ R.good x := flag_nonneg _

omit [DecidableEq ι] [Fintype ι] in
theorem good_one (hx : R.success x) : R.good x = 1 := flag_one hx

omit [DecidableEq ι] [Fintype ι] in
theorem good_zero (hx : ¬R.success x) : R.good x = 0 := flag_zero hx

omit [DecidableEq ι] [Fintype ι] in
theorem spare_fixed (i : ι) : Ignores {i} (fun x => R.spare i x * R.good x) := by
  intro x y h
  have he := R.stable i x y h
  by_cases hl : (R.read i x).card ≤ 1
  · have hi : R.success x ↔ R.success y := R.single i x y h hl
    simp only [spare,he,good,hi]
  have hr : (R.read i x).card = 2 := by have := R.cap i x; omega
  simp [spare,← he,hr]

def ratio (i : ι) (S : Finset ι) := C.density i (C.avg S R.good)

theorem ratio_pos (i : ι) (S : Finset ι) (hx : R.success x) : 0 < R.ratio C i S x :=
  C.density_pos (C.avg_nonneg S R.good_nonneg) i
    (C.avg_pos S R.good_nonneg (by rw [R.good_one hx]; exact zero_lt_one))

theorem ratio_ignore (i : ι) (S : Finset ι) : Ignores S (R.ratio C i S) :=
  C.density_ignores (C.avg_ignores S _) i

theorem ratio_ineq (i : ι) (S : Finset ι) :
    0 ≤ C.law.eval (fun x => R.good x * ((2 + R.spare i x) * Real.log (R.ratio C i S x))) := by
  let u := fun x => R.spare i x * R.good x
  have hu (x) : 0 ≤ u x := mul_nonneg (R.spare_nonneg i x) (R.good_nonneg x)
  have hf := C.avg_nonneg S R.good_nonneg
  have he := C.correction i hf (C.avg_nonneg S hu)
    (C.avg_le S (fun x => mul_le_mul_of_nonneg_right (R.spare_le i x) (R.good_nonneg _)))
    (C.avg_preserve S (R.spare_fixed i))
  let l := fun x => Real.log (R.ratio C i S x)
  have hl : Ignores S l := fun x y h => congrArg Real.log (R.ratio_ignore C i S x y h)
  change 0 ≤ C.law.eval (fun x => (2*C.avg S R.good x + C.avg S u x) * l x) at he
  simp only [add_mul,mul_assoc (2:ℝ),Weighted.eval_add,Weighted.eval_mul,
    C.avg_test S _ hl] at he
  rw [← Weighted.eval_mul, ← Weighted.eval_add] at he
  refine he.trans_eq (C.law.eval_congr ?_)
  intro x _
  dsimp only [l,u]; ring

theorem ratio_log (i : ι) (S : Finset ι) (hx : R.success x) :
    Real.log (R.ratio C i S x) =
      Real.log (C.avg S R.good x) - Real.log (C.avg (insert i S) R.good x) := by
  have hf (D : Finset ι) := C.avg_pos D R.good_nonneg
    (x := x) (by rw [R.good_one hx]; exact zero_lt_one)
  rw [ratio,Coins.density,C.avg_step,Real.log_div (hf _).ne' (hf _).ne']

end Reading
end Mott
