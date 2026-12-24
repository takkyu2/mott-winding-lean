module

public import Mott.Drift

/-! # Uniform exponential concentration over schedules after averaging the fair coins -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}

variable {f g : Site L → ℝ}


theorem mean_value (P : PM (Chime L)) (g f : Site L → ℝ) :
    P.law.eval (fun c => value (soft c g) f) = value g (blend P f) := by
  simp_rw [adjoint]
  unfold value blend
  rw [Weighted.eval_sum _ _ (fun x c => g x * soft c f x)]
  exact sum_congr rfl fun _ _ => Weighted.eval_mul _ _ _

theorem exp_step (P : PM (Chime L)) (hf : Gentle f) (hg : value g g ≤ 1) :
    P.law.eval (fun c =>
      Real.exp (value (soft c g) f/2 + value (soft c g) (soft c g)/4)) ≤
      Real.exp (value g (blend P f)/2 + value g g/4) := by
  let a := value g f/2 + value g g/4
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-a))
  rw [← Weighted.eval_mul,← Real.exp_add]
  refine (P.law.eval_mono (g := fun c => 1 + (value (soft c g) f - value g f)* (1/2))
    (fun c _ => ?_)).trans ?_
  · rw [← Real.exp_add,show -a + (value (soft c g) f/2 + value (soft c g) (soft c g)/4) =
        (value (soft c g) f - value g f)/2 - (value g g - value (soft c g) (soft c g))/4 by
        unfold a; ring,mul_one_div]
    exact soft_exp hf hg c
  rw [Weighted.eval_add,Weighted.eval_right,Weighted.eval_sub,mean_value,
    Weighted.eval_const,Weighted.eval_const,PM.total,mul_one,mul_one]
  refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
  unfold a; ring

theorem schedule_mgf (hp : Full P ρ) (hf : Gentle f) (hg : value g g ≤ 1) (n : ℕ) :
    (P.words n).eval (fun w => Real.exp (value g (through w f)/2)) ≤
      Real.exp (value g (walk P n f)/2 + value g g/4) := by
  induction n generalizing g with
  | zero =>
    rw [PM.words_nil,through,walk,Real.exp_le_exp]
    exact le_add_of_nonneg_right (div_nonneg (value_pos _) (by norm_num))
  | succ n ih =>
    rw [PM.words_cons,walk]
    refine le_trans (P.law.eval_mono (fun c _ => ?_)) (exp_step P (hf.walk hp n) hg)
    simp only [through,← adjoint c g]
    exact ih ((soft_le c g).trans hg)

def point (x : Site L) (y : Site L) := flag (y = x)

theorem point_value (x : Site L) (f : Site L → ℝ) : value (point x) f = f x := by
  simp [value,point,flag]

theorem upper_tail (hp : Full P ρ) (hf : Gentle f) (n : ℕ) (x : Site L) (t : ℝ) :
    (P.words n).event (fun w => walk P n f x + t ≤ through w f x) ≤
      Real.exp (1/4 - t/2) := by
  have he : value (point x) (point x) = 1 := by rw [point_value,point,flag_one rfl]
  have hh := schedule_mgf hp hf he.le n
  rw [he] at hh
  simp only [point_value] at hh
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((walk P n f x + t)/2))
  rw [← Real.exp_add,show (walk P n f x + t)/2 + (1/4 - t/2) =
      walk P n f x / 2 + 1/4 by ring]
  refine le_trans ?_ hh
  exact Weighted.markov _ (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ h => Real.exp_le_exp.mpr (by linarith))

theorem lower_tail (hp : Full P ρ) (hf : Gentle f) (n : ℕ) (x : Site L) (t : ℝ) :
    (P.words n).event (fun w => through w f x ≤ walk P n f x - t) ≤
      Real.exp (1/4 - t/2) := by
  refine (Weighted.event_mono _ ?_).trans (upper_tail hp hf.neg n x t)
  intro w _ hw
  rw [through_neg,walk_neg,Pi.neg_apply,Pi.neg_apply]; linarith

end Chime
end Mott
