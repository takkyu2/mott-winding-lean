module

public import Winding.ForkSum

/-! # Off-diagonal terms of the inner score -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}


variable {C₀ E : Finset α} (n : Finset α → Finset α → ℝ)

def innerPair (T : Finset α) (i j : ι) (a : Toss ι) :=
  if i ≠ j ∧ T ∈ loops (D.run a) then increment D n T a i * increment D n T a j else 0

def joinedPair (T : Finset α) (i j : ι) (a : Toss ι) :=
  if T ∉ loops (D.run a) ∧ T ∈ loops (D.run (turn i (turn j a))) then
    increment D n T (turn i (turn j a)) i * increment D n T (turn i (turn j a)) j else 0

theorem inner_reindex (hb : D.Built) (hi : i ∈ gates D T) (hj : j ∈ gates D T) :
    (fair ι).law.eval (innerPair D n T i j) = (fair ι).law.eval (joinedPair D n T i j) := by
  by_cases hij : i = j
  · subst j
    exact Weighted.eval_congr _ fun a _ => by simp [innerPair,joinedPair]
  have h (a : Toss ι) : innerPair D n T i j a =
      crossed D n T i j a + joinedPair D n T i j (turn i (turn j a)) := by
    have ht : turn i (turn j (turn i (turn j a))) = a := by
      rw [turn_comm i j a,turn_twice,turn_twice]
    simp only [innerPair,crossed,joinedPair,ht,hij,ne_eq,not_false_eq_true,true_and]
    by_cases ha : T ∈ loops (D.run a) <;>
      by_cases hk : T ∈ loops (D.run (turn i (turn j a))) <;> simp [ha,hk]
  rw [funext h,Weighted.eval_add,interlaced_mean D n hb hij hi hj,zero_add,turns_avg]

def centreTerm (i j : ι) (A B C₀ : Finset α) :=
  skewAt D i A B * n (A ∪ C₀) B * (skewAt D j A C₀ * n (A ∪ B) C₀)

theorem join_tri (hb : D.Built) (hn : Skew n) (hi : i ∈ gates D T) (hj : j ∈ gates D T)
    (a : Toss ι) : triSum (D.run a) T (centreTerm D n i j) = joinedPair D n T i j a := by
  rw [joinedPair]
  refine Eq.trans ?_ (fork_sum D hb hi hj a (centreTerm D n i j) _ ?_)
  · unfold triSum
    refine sum_congr rfl fun t _ => ?_
    split
    · by_cases he : Meets D i t.1 t.2.1
      · by_cases hf : Meets D j t.1 t.2.2
        · simp [he,hf]
        simp [centreTerm,skew_zero D hf,hf]
      simp [centreTerm,skew_zero D he,he]
    rfl
  intro P Q R h he hb₁ hb₂
  have hj' := h.swap.increment D n hb hn hb₂ hb₁
  rw [union_right_comm,turn_comm j i a] at hj'
  rw [he,h.increment D n hb hn hb₁ hb₂,hj',centreTerm]

theorem inner_average (hb : D.Built) (hn : Skew n) (hi : i ∈ gates D T) (hj : j ∈ gates D T) :
    (fair ι).law.eval (innerPair D n T i j) =
    (fair ι).law.eval (fun a => triSum (D.run a) T (centreTerm D n i j)) := by
  simp_rw [join_tri D n hb hn hi hj]
  exact inner_reindex D n hb hi hj

end Mott.Wind.Probe
