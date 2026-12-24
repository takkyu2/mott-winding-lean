module

public import Winding.FrozenRates

/-! # A Cauchy estimate on one fibre and nested resampling -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J K F : Finset ι} {x y : Toss ι}

theorem sq_eval {β : Type} (m : Weighted β) (u v : β → ℝ) :
    m.eval (fun x => u x * v x) ^ 2 ≤ m.eval (fun x => u x ^ 2) *
      m.eval (fun x => v x ^ 2) := by
  let t := fun f x => Real.sqrt (m.w x) * (f : β → ℝ) x
  have he (f g : β → ℝ) :
      ∑ x ∈ m.dom, t f x * t g x = m.eval (fun x => f x * g x) := by
    refine sum_congr rfl fun x hx => ?_
    dsimp only [t]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (m.nonneg x hx)]
  have hi := sum_mul_sq_le_sq_mul_sq m.dom (t u) (t v)
  simp only [sq (t u _),sq (t v _),he] at hi
  simpa only [sq] using hi

theorem square_diff (C : Coins ι) (J : Finset ι) (x : Toss ι) (u v : Toss ι → ℝ) :
    (C.avg J (fun a => u a ^ 2) x - C.avg J (fun a => v a ^ 2) x)^2 ≤
       2 * (C.avg J (fun a => u a ^ 2) x + C.avg J (fun a => v a ^ 2) x) *
        C.avg J (fun a => (u a-v a)^2) x := by
  let f := fun a => u (mix J x a)
  let g := fun a => v (mix J x a)
  have he := sq_eval C.law (f + g) (f - g)
  have hh (a : Toss ι) : (f + g) a * (f - g) a = f a ^ 2 - g a ^ 2 := by
    rw [Pi.add_apply,Pi.sub_apply]; ring
  simp_rw [hh] at he
  rw [Weighted.eval_sub] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_
    (C.law.eval_nonneg fun a _ => sq_nonneg ((f-g) a)))
  change C.law.eval (fun a => (f+g) a ^ 2) ≤
    2 * (C.law.eval (fun a => f a ^ 2) + C.law.eval (fun a => g a ^ 2))
  rw [← Weighted.eval_add,← Weighted.eval_mul]
  exact C.law.eval_mono fun a _ => by rw [Pi.add_apply]; linarith only [sq_nonneg (f a - g a)]

theorem nested (C : Coins ι) (hk : K ⊆ J) (x : Toss ι) (u : Toss ι → ℝ) :
    C.avg J (C.avg K u) x = C.avg J u x := by
  have he : (fun a => C.avg K u (mix J x a)) =
      C.avg K (fun b => u (mix J x b)) := by
    funext a
    refine C.law.eval_congr fun b _ => congrArg u ?_
    funext i
    by_cases hi : i ∈ K
    · simp [mix,hi,hk hi]
    simp [mix,hi]
  change C.law.eval (fun a => C.avg K u (mix J x a)) = _
  rw [he,C.avg_integral]
  rfl

end Mott.Wind.Freeze
