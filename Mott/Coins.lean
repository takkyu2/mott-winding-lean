module

public import Mott.Weighted

/-! # Conditional averages on a finite product of independent switches
Coordinates with deterministic outcomes can be included in the fixed wiring. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]


abbrev Toss (ι : Type) := ι → Bool

def mix (S : Finset ι) (x y : Toss ι) : Toss ι :=
  fun i => if i ∈ S then y i else x i

def Apart (S : Finset ι) (x y : Toss ι) := ∀ i, i ∉ S → x i = y i

def Ignores (S : Finset ι) (f : Toss ι → ℝ) := ∀ x y, Apart S x y → f x = f y

variable {S T : Finset ι} {i : ι} {x y : Toss ι} {f g : Toss ι → ℝ}

theorem mix_self (S : Finset ι) (x : Toss ι) : mix S x x = x := by funext i; simp [mix]

theorem mix_apart (S : Finset ι) (x y : Toss ι) : Apart S x (mix S x y) :=
  fun i hi => by simp [mix,hi]

omit [DecidableEq ι] in
theorem Apart.symm (h : Apart S x y) : Apart S y x := fun i hi => (h i hi).symm

omit [DecidableEq ι] in
theorem Ignores.mono (h : Ignores S f) (hs : T ⊆ S) : Ignores T f :=
  fun _ _ he => h _ _ fun _ hi => he _ fun ht => hi (hs ht)

omit [DecidableEq ι] in
theorem Ignores.sub (h : Ignores S f) (hg : Ignores S g) : Ignores S (fun x => f x - g x) :=
  fun _ _ he => by dsimp only; rw [h _ _ he,hg _ _ he]

theorem Ignores.union (h : Ignores S f) (h' : Ignores T f) : Ignores (S ∪ T) f := by
  intro x y he
  rw [h _ _ (mix_apart S x y)]
  apply h'
  intro i hi
  by_cases hs : i ∈ S
  · simp [mix,hs]
  simp only [mix,ite_eq_right hs]
  exact he _ (by simp [hs,hi])

structure Coins (ι : Type) where
  p : ι → Bool → ℝ
  pos : ∀ i b, 0 < p i b
  prob : ∀ i, ∑ b, p i b = 1

def fair (ι : Type) : Coins ι where
  p _ _ := 1/2
  pos _ _ := by norm_num
  prob _ := by norm_num

namespace Coins
variable [Fintype ι] (C : Coins ι)

def law : Weighted (Toss ι) where
  dom := univ
  w x := ∏ i, C.p i (x i)
  nonneg _ _ := prod_nonneg fun _ _ => (C.pos _ _).le

@[simp] theorem mem_dom (x : Toss ι) : x ∈ C.law.dom := mem_univ _

theorem positive (x : Toss ι) : 0 < C.law.w x := prod_pos fun _ _ => C.pos _ _

@[simp] theorem total : C.law.total = 1 := by
  change (∑ x : Toss ι, ∏ i, C.p i (x i)) = 1
  rw [← Fintype.prod_sum C.p]; simp only [C.prob,prod_const_one]

theorem eval_pos (hf : ∀ x, 0 ≤ f x) {x : Toss ι} (hx : 0 < f x) : 0 < C.law.eval f :=
  lt_of_lt_of_le (mul_pos (C.positive x) hx)
    (single_le_sum (f := fun y => C.law.w y * f y)
      (fun y _ => mul_nonneg (C.positive _).le (hf y)) (C.mem_dom x))

def avg (S : Finset ι) (f : Toss ι → ℝ) (x : Toss ι) :=
  C.law.eval fun y => f (mix S x y)

theorem avg_const (S : Finset ι) (a : ℝ) (x : Toss ι) : C.avg S (fun _ => a) x = a := by
  rw [avg,Weighted.eval_const,C.total,mul_one]

theorem avg_empty (f : Toss ι → ℝ) (x : Toss ι) : C.avg ∅ f x = f x := by
  have h (y) : mix ∅ x y = x := by funext i; simp [mix]
  simp only [avg,h,Weighted.eval_const,C.total,mul_one]

theorem avg_all (f : Toss ι → ℝ) (x : Toss ι) : C.avg univ f x = C.law.eval f := by
  have h (y) : mix univ x y = y := by funext i; simp [mix]
  simp only [avg,h]

theorem avg_mono (S : Finset ι) (h : ∀ x, f x ≤ g x) (x : Toss ι) :
    C.avg S f x ≤ C.avg S g x := C.law.eval_mono fun _ _ => h _

theorem avg_nonneg (S : Finset ι) (hf : ∀ x, 0 ≤ f x) (x : Toss ι) : 0 ≤ C.avg S f x :=
  C.law.eval_nonneg fun _ _ => hf _

theorem avg_pos (S : Finset ι) (hf : ∀ x, 0 ≤ f x) (hx : 0 < f x) :
    0 < C.avg S f x := C.eval_pos (fun _ => hf _) (x := x) (by rwa [mix_self])

theorem avg_ignores (S : Finset ι) (f : Toss ι → ℝ) : Ignores S (C.avg S f) := by
  intro x y h
  refine C.law.eval_congr fun z _ => congrArg f ?_
  funext i
  by_cases hi : i ∈ S
  · simp [mix,hi]
  simp [mix,hi,h i hi]

theorem avg_preserve (S : Finset ι) (h : Ignores T f) : Ignores T (C.avg S f) := by
  intro x y he
  refine C.law.eval_congr fun z _ => h _ _ ?_
  intro i hi
  simp [mix,he i hi]

theorem mix_prod (S : Finset ι) (x y : Toss ι) :
    C.law.w (mix S x y) * C.law.w (mix S y x) = C.law.w x * C.law.w y := by
  simp only [law, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [mix,hi,mul_comm]

def remix (S : Finset ι) : Perm (Toss ι × Toss ι) :=
  let r := fun p : Toss ι × Toss ι => (mix S p.1 p.2,mix S p.2 p.1)
  have h : Function.Involutive r := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [r,mix,hi]
  ⟨r,r,h,h⟩

theorem avg_integral (S : Finset ι) (f : Toss ι → ℝ) : C.law.eval (C.avg S f) = C.law.eval f := by
  let g := fun p : Toss ι × Toss ι => C.law.w p.1 * C.law.w p.2 * f p.1
  have he := Equiv.sum_comp (remix S) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have hh (x : Toss ι) : (∑ y : Toss ι, C.law.w x * C.law.w y * f x) = C.law.w x * f x := by
    rw [← sum_mul,← mul_sum,show ∑ y, C.law.w y = 1 from C.total, mul_one]
  have hr (x y) : remix S (x,y) = (mix S x y,mix S y x) := rfl
  simp only [g,hr,C.mix_prod,hh] at he
  simp only [Weighted.eval,avg,mul_sum,← mul_assoc]
  exact he

theorem avg_test (S : Finset ι) (f : Toss ι → ℝ) (hg : Ignores S g) :
    C.law.eval (fun x => C.avg S f x * g x) = C.law.eval (fun x => f x * g x) := by
  rw [← C.avg_integral S (fun x => f x * g x)]
  apply C.law.eval_congr
  intro x _
  unfold avg Weighted.eval
  rw [sum_mul]
  exact sum_congr rfl fun y _ => by dsimp only; rw [← hg _ _ (mix_apart S x y),mul_assoc]

end Coins
end Mott
