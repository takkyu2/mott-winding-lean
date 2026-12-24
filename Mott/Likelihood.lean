module

public import Mathlib.Algebra.BigOperators.Field
public import Mott.Coins
public import Mott.EntropyScalar

/-! # Conditional likelihood on one additional revealed switch -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]


namespace Coins
variable [Fintype ι] (C : Coins ι) {S T : Finset ι} {i : ι} {x y : Toss ι}
  {f g u : Toss ι → ℝ}

theorem avg_unique (hf : Ignores S f) (hg : Ignores S g)
    (he : ∀ t, Ignores S t →
      C.law.eval (fun x => f x * t x) = C.law.eval (fun x => g x * t x)) :
    f = g := by
  have h : C.law.eval (fun x => (f x - g x)^2) = 0 := by
    have h' := he _ (hf.sub hg)
    simp only [sq,sub_mul,C.law.eval_sub,h',sub_self]
  funext x
  by_contra hn
  have hl := C.eval_pos (f := fun x => (f x - g x)^2)
    (fun _ => sq_nonneg _) (x := x) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  exact hl.ne' h

theorem avg_union (T S : Finset ι) (f : Toss ι → ℝ) :
    C.avg T (C.avg S f) = C.avg (T ∪ S) f := by
  refine C.avg_unique ((C.avg_ignores T _).union
    (C.avg_preserve T (C.avg_ignores S f))) (C.avg_ignores _ _) ?_
  intro g hg
  rw [C.avg_test T _ (hg.mono subset_union_left),C.avg_test S _ (hg.mono subset_union_right),
    C.avg_test _ _ hg]

theorem avg_step (i : ι) (S : Finset ι) (f : Toss ι → ℝ) :
    C.avg {i} (C.avg S f) = C.avg (insert i S) f := by
  rw [C.avg_union,singleton_union]

theorem avg_fixed (hf : Ignores S f) : C.avg S f = f := by
  funext x
  rw [← C.avg_const S (f x) x]
  exact C.law.eval_congr fun y _ => (hf _ _ (mix_apart _ _ _)).symm

theorem avg_scale (S : Finset ι) (a : ℝ) (f : Toss ι → ℝ) (x : Toss ι) :
    C.avg S (fun x => a * f x) x = a * C.avg S f x :=
  C.law.eval_mul a _

theorem avg_le (S : Finset ι) (hu : ∀ x, u x ≤ 2*f x) (x : Toss ι) :
    C.avg S u x ≤ 2 * C.avg S f x := by
  rw [← C.avg_scale]
  exact C.avg_mono S hu x

def density (i : ι) (f : Toss ι → ℝ) (x : Toss ι) := f x / C.avg {i} f x

theorem density_ignores (hf : Ignores S f) (i : ι) : Ignores S (C.density i f) := by
  intro x y h
  rw [density,density,hf _ _ h,C.avg_preserve {i} hf _ _ h]

theorem density_nonneg (hf : ∀ x, 0 ≤ f x) (i : ι) (x : Toss ι) :
    0 ≤ C.density i f x := div_nonneg (hf _) (C.avg_nonneg _ hf _)

theorem density_pos (hf : ∀ x, 0 ≤ f x) (i : ι) (hx : 0 < f x) :
    0 < C.density i f x := div_pos hx (C.avg_pos _ hf hx)

theorem density_avg (i : ι) (f : Toss ι → ℝ) (x : Toss ι) :
    C.avg {i} (C.density i f) x ≤ 1 := by
  have he : C.avg {i} (C.density i f) x = C.avg {i} f x / C.avg {i} f x := by
    rw [avg,avg]
    unfold Weighted.eval
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [density]
    rw [← C.avg_ignores {i} f _ _ (mix_apart {i} x y), ← mul_div_assoc]
    rfl
  rw [he]
  by_cases hz : C.avg {i} f x = 0
  · simp [hz]
  rw [div_self hz]

/-- The first-order term vanishes after averaging the switch. -/
theorem drift_zero (i : ι) (f : Toss ι → ℝ) (hg : Ignores {i} g) :
    C.law.eval (fun x => g x * (f x - C.avg {i} f x)) = 0 := by
  simp only [mul_comm (g _),sub_mul,C.law.eval_sub,C.avg_test {i} f hg,sub_self]

theorem correction (i : ι) (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, 0 ≤ u x)
    (huf : ∀ x, u x ≤ 2*f x) (hi : Ignores {i} u) :
    0 ≤ C.law.eval (fun x => (2*f x + u x) * Real.log (C.density i f x)) := by
  let g := fun x => 2 + u x / C.avg {i} f x
  have hg : Ignores {i} g := by
    intro x y he
    simp only [g,hi _ _ he,C.avg_ignores {i} f _ _ he]
  rw [← C.drift_zero i f hg]
  refine C.law.eval_mono fun x _ => ?_
  have hh := C.avg_le {i} huf x
  rw [C.avg_fixed hi] at hh
  refine information_step (hf _) (C.avg_nonneg _ hf _) (hu x) (huf x) hh ?_
  intro hz
  by_contra hn
  exact (C.avg_pos {i} hf (lt_of_le_of_ne (hf x) (Ne.symm hn))).ne' hz

end Coins
end Mott
