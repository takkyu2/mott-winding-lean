module

public import Mott.Relative
public import Mott.Average

/-! # Orientation symmetry of the single-particle marginal -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}

variable [NeZero L]
open Circle
variable {f g : Site L → ℝ}


omit [NeZero L] in
theorem walk_eval (P : PM (Chime L)) (n : ℕ) (f : Site L → ℝ) (x : Site L) :
    walk P n f x = ((ringing P).words n).eval (fun w => f (ride w x)) := by
  induction n generalizing x with
  | zero => simp [walk,ride]
  | succ n ih =>
    rw [walk,blend_ring,PM.words_cons]
    exact Weighted.eval_congr _ fun a _ => ih _

def finish (P : PM (Chime L)) (n : ℕ) (x : Site L) :=
  ((ringing P).words n).push fun w => ride w x

omit [NeZero L] in
theorem finish_eval (P : PM (Chime L)) (n : ℕ) (f : Site L → ℝ) (x : Site L) :
    (finish P n x).eval f = walk P n f x := by rw [finish,Weighted.push_eval,walk_eval]

omit [NeZero L] in
theorem finish_total (P : PM (Chime L)) (n : ℕ) (x : Site L) :
    (finish P n x).total = 1 := by rw [finish,Weighted.push_total,PM.words_total]

abbrev Sign := Axis → Bool

def front (o : Sign) (x y : Site L) : Site L :=
  fun i => if o i then y i - x i else x i - y i

theorem front_ahead (o : Sign) (x y : Site L) (i : Axis) :
    front o x (ahead y i) = if o i then ahead (front o x y) i else behind (front o x y) i := by
  funext j
  by_cases h : j = i
  · subst j; cases hh : o i <;> simp [front,ahead,behind,hh] <;> abel
  cases hh : o i <;> simp [front,ahead,behind,hh,h]

theorem front_behind (o : Sign) (x y : Site L) (i : Axis) :
    front o x (behind y i) = if o i then behind (front o x y) i else ahead (front o x y) i := by
  funext j
  by_cases h : j = i
  · subst j; cases hh : o i <;> simp [front,ahead,behind,hh] <;> abel
  cases hh : o i <;> simp [front,ahead,behind,hh,h]

theorem walk_front (hp : Full P ρ) (o : Sign) (x y : Site L) (f : Site L → ℝ) (n : ℕ) :
    walk P n (fun z => f (front o x z)) y = walk P n f (front o x y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk,blend_delta hp,blend_delta hp,ih]
    congr 2
    unfold laplace
    refine sum_congr rfl fun i _ => ?_
    rw [ih,ih,ih,front_ahead,front_behind]
    cases he : o i <;> simp [add_comm]

@[simp] theorem front_same (o : Sign) (x : Site L) : front o x x = 0 := by
  funext i; simp [front]

theorem finish_front (hp : Full P ρ) (o : Sign) (x : Site L) (f : Site L → ℝ) (n : ℕ) :
    (finish P n x).eval (fun z => f (front o x z)) = (finish P n 0).eval f := by
  rw [finish_eval,finish_eval,walk_front hp,front_same]

theorem walk_axis (hp : Full P ρ) (i : Axis) (x : Site L) (f : Fin L → ℝ) (n : ℕ) :
    walk P n (fun z => f (z i)) x = heat ρ n f (x i) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walk,blend_delta hp,heat,show walk P n (fun z => f (z i)) =
      (fun z => heat ρ n f (z i)) by exact funext ih,axis_laplace,Circle.step]; ring

theorem Gentle.front (hf : Gentle f) (o : Sign) (x : Site L) :
    Gentle (fun y => f (front o x y)) := by
  intro y i
  dsimp only
  rw [front_ahead]
  split
  · exact hf _ _
  rw [abs_sub_comm]
  simpa only [ahead_behind] using hf (behind (Chime.front o x y) i) i

end Chime
end Mott
