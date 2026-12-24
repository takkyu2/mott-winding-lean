module

public import Mott.Heat

/-! # Autocorrelations of the lazy heat kernel attain their maximum at zero -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace Circle
variable [NeZero L] {p : ℝ} {f g : Fin L → ℝ}


def inner (f g : Fin L → ℝ) := ∑ x, f x * g x
def translate (f : Fin L → ℝ) (d : Fin L) := fun x => f (x+d)
def overlap (p : ℝ) (n : ℕ) (f : Fin L → ℝ) (d : Fin L) :=
  inner f (translate (heat p n f) d)

omit [NeZero L] in
theorem inner_comm (f g : Fin L → ℝ) : inner f g = inner g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem inner_step (p : ℝ) (f g : Fin L → ℝ) :
    inner f (step p g) = inner f g - p * inner (grad f) (grad g) := by
  have h1 := sum_shift (fun x => f x * g x) 1
  have h2 := sum_shift (fun x => f x * g (x-1)) 1
  simp only [add_sub_cancel_right] at h2
  simp only [inner,step,grad,mul_add,mul_sub,sub_mul,sum_add_distrib,sum_sub_distrib,
    mul_left_comm (f _) p,one_mul,mul_left_comm (f _) (2*p),← mul_sum]
  linarith only [congrArg (p * ·) h1,congrArg (p * ·) h2]

theorem self_adjoint (p : ℝ) (f g : Fin L → ℝ) :
    inner (step p f) g = inner f (step p g) := by
  rw [inner_comm,inner_step,inner_step,inner_comm g f,inner_comm (grad g)]

theorem Lazy.inner_nonneg (hp : Lazy p) (f : Fin L → ℝ) : 0 ≤ inner f (step p f) := by
  have hh : inner (grad f) (grad f) ≤ 4 * inner f f := by
    have he : ∑ x, (grad f x) * (grad f x) ≤
        ∑ x, (2 * (f (x+1)*f (x+1)) + 2 * (f x * f x)) :=
      sum_le_sum fun x _ => by unfold grad; nlinarith [sq_nonneg (f (x+1) + f x)]
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_shift (fun x => f x * f x) 1] at he
    unfold inner; linarith
  have h₀ : 0 ≤ inner f f := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [inner_step]
  linarith only [mul_le_mul_of_nonneg_left hh hp.nonneg,
    mul_le_mul_of_nonneg_right hp.small h₀]

theorem step_heat (p : ℝ) (n : ℕ) (f : Fin L → ℝ) :
    heat p n (step p f) = step p (heat p n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [heat,ih,heat]

theorem heat_translate (p : ℝ) (n : ℕ) (f : Fin L → ℝ) (d : Fin L) :
    heat p n (translate f d) = translate (heat p n f) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [heat,ih,heat]
    funext x
    simp only [step,translate,show x+1+d=x+d+1 by abel,show x-1+d=x+d-1 by abel]

theorem heat_sub (p : ℝ) (n : ℕ) (f g : Fin L → ℝ) :
    heat p n (f-g) = heat p n f - heat p n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [heat,ih,heat,heat]
    funext x
    simp only [step,Pi.sub_apply]; ring

theorem heat_adjoint (p : ℝ) (n : ℕ) (f g : Fin L → ℝ) :
    inner (heat p n f) g = inner f (heat p n g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => rw [heat,self_adjoint,ih,step_heat,heat]

theorem Lazy.quadratic (hp : Lazy p) (n : ℕ) (f : Fin L → ℝ) :
    0 ≤ inner f (heat p n f) := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => exact sum_nonneg fun _ _ => mul_self_nonneg _
  | one => exact hp.inner_nonneg f
  | more n ih _ =>
    rw [heat,heat,← self_adjoint,← step_heat]
    exact ih _

theorem Lazy.peak (hp : Lazy p) (n : ℕ) (f : Fin L → ℝ) (d : Fin L) :
    overlap p n f d ≤ overlap p n f 0 := by
  have he := hp.quadratic n (f - translate f d)
  rw [heat_sub,heat_translate] at he
  have h1 : inner (translate f d) (translate (heat p n f) d) = inner f (heat p n f) :=
    sum_shift (fun x => f x * heat p n f x) d
  have h2 : inner (translate f d) (heat p n f) = inner f (translate (heat p n f) d) := by
    rw [← heat_adjoint,heat_translate,inner_comm]
  have h3 : translate (heat p n f) 0 = heat p n f := by funext x; simp [translate]
  rw [overlap,overlap,h3]
  simp only [inner,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib] at he h1 h2 ⊢
  linarith

theorem overlap_step (p : ℝ) (n : ℕ) (f : Fin L → ℝ) (d : Fin L) :
    overlap p (n+1) f d = step p (overlap p n f) d := by
  simp only [overlap,inner,translate,heat,step,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [← add_assoc,← add_sub_assoc]; ring

end Circle
end Mott
