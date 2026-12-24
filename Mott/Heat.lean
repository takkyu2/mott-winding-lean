module

public import Mott.Observation
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Abel

/-! # Dissipation for a lazy walk on one coordinate circle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace Circle
variable [NeZero L] {p : ℝ} {f g : Fin L → ℝ}


structure Lazy (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  small : p ≤ 1/4

def step (p : ℝ) (f : Fin L → ℝ) (x : Fin L) :=
  (1-2*p)*f x + p*(f (x+1) + f (x-1))

noncomputable def heat (p : ℝ) : ℕ → (Fin L → ℝ) → Fin L → ℝ
  | 0, f => f
  | n+1, f => step p (heat p n f)

def normSq (f : Fin L → ℝ) := ∑ x, (f x)^2

def grad (f : Fin L → ℝ) (x : Fin L) := f (x+1) - f x

theorem sum_shift (f : Fin L → ℝ) (d : Fin L) : ∑ x, f (x+d) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight d) f

theorem step_mass (p : ℝ) (f : Fin L → ℝ) : ∑ x, step p f x = ∑ x, f x := by
  simp only [step,sub_eq_add_neg (a := (_ : Fin L)),sum_add_distrib,← mul_sum,sum_shift]
  ring

theorem heat_mass (p : ℝ) (n : ℕ) (f : Fin L → ℝ) : ∑ x, heat p n f x = ∑ x, f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [heat,step_mass,ih]

theorem Lazy.heat_nonneg (hp : Lazy p) (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    ∀ x, 0 ≤ heat p n f x := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro x
    rw [heat,step]
    exact add_nonneg (mul_nonneg (by linarith [hp.small]) (ih x))
      (mul_nonneg hp.nonneg (add_nonneg (ih _) (ih _)))

theorem step_grad (p : ℝ) (f : Fin L → ℝ) : grad (step p f) = step p (grad f) := by
  funext x
  simp only [grad,step,add_sub_cancel_right,sub_add_cancel]
  ring

theorem Lazy.point (hp : Lazy p) (a b c : ℝ) :
    ((1-2*p)*a+p*(b+c))^2 + p/2 * (b-a)^2 ≤ (1-2*p)*a^2+p*(b^2+c^2) := by
  have hn := hp.nonneg
  have hu : 0 ≤ 1-2*p := by linarith [hp.small]
  have hv : 0 ≤ 1/2-2*p := by linarith [hp.small]
  have he : (1-2*p)*a^2+p*(b^2+c^2) =
      ((1-2*p)*a+p*(b+c))^2 + p/2*(b-a)^2 +
        (p*(1/2-2*p)*(b-a)^2 + p*(1-2*p)*(c-a)^2 + p^2*(b-c)^2) := by ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

omit [NeZero L] in
theorem normSq_nonneg (f : Fin L → ℝ) : 0 ≤ normSq f := sum_nonneg fun _ _ => sq_nonneg _

theorem Lazy.step_cost (hp : Lazy p) (f : Fin L → ℝ) :
    normSq (step p f) + p/2 * normSq (grad f) ≤ normSq f := by
  unfold normSq
  rw [mul_sum,← sum_add_distrib]
  exact (sum_le_sum (s := univ) (fun x _ => hp.point (f x) (f (x+1)) (f (x-1)))).trans_eq
    (step_mass p (fun x => (f x)^2))

theorem Lazy.contract (hp : Lazy p) (f : Fin L → ℝ) : normSq (step p f) ≤ normSq f :=
  (le_add_of_nonneg_right (mul_nonneg (div_nonneg hp.nonneg (by norm_num))
    (normSq_nonneg _))).trans (hp.step_cost f)

theorem Lazy.smooth (hp : Lazy p) (n : ℕ) (f : Fin L → ℝ) :
    normSq (heat p n f) + n*(p/2) * normSq (grad (heat p n f)) ≤ normSq f := by
  induction n with
  | zero => simp [heat]
  | succ n ih =>
    rw [heat,step_grad,Nat.cast_succ]
    have hh := hp.contract (grad (heat p n f))
    have hn := hp.nonneg
    have hk := mul_le_mul_of_nonneg_left hh (show 0 ≤ ((n:ℝ)+1)*(p/2) by positivity)
    linarith only [ih,hk,hp.step_cost (heat p n f)]

theorem Lazy.edge (hp : Lazy p) (n : ℕ) (f : Fin L → ℝ) (x : Fin L) :
    n*(p/2) * (heat p n f (x+1) - heat p n f x)^2 ≤ normSq f := by
  have hn := hp.nonneg
  have ht : (grad (heat p n f) x)^2 ≤ normSq (grad (heat p n f)) :=
    single_le_sum (f := fun y => (grad (heat p n f) y)^2) (fun _ _ => sq_nonneg _) (mem_univ x)
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)*(p/2))).trans
    ((le_add_of_nonneg_left (normSq_nonneg _)).trans (hp.smooth n f))

end Circle
end Mott
