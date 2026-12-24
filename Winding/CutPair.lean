module

public import Winding.PinPair

/-! # Conditional integration by parts for a single cut -/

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

variable (R : Finset α → ι → ℝ) (G : Finset α → Finset (Finset α) → ℝ)

def cutCost (a : Toss ι) (i : ι) :=
  ∑ T ∈ loops (D.run a), if i ∈ gates D T then
    R T i * increment D n T a i * G T (outside (D.run a) T) else 0

theorem cut_cost_sum (a : Toss ι) :
    ∑ i, cutCost D n R G a i =
      ∑ T ∈ loops (D.run a), internal D n (R T) T a * G T (outside (D.run a) T) := by
  unfold cutCost
  rw [sum_comm]
  exact sum_congr rfl fun T _ => by rw [internal,sum_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem cut_cost_flip (hb : D.Built) (hn : Skew n) (a : Toss ι) (i : ι) :
    cutCost D n R G (turn i a) i =
    if SplitAt D (D.run a) i then
      R (spanAt D (D.run a) i) i *
      n (loop (D.run a) (D.left i)) (loop (D.run a) (D.right i)) *
      G (spanAt D (D.run a) i) (outside (D.run a) (spanAt D (D.run a) i)) else 0 := by
  rw [cutCost]
  by_cases hi : SplitAt D (D.run a) i
  · have hg := span_gates D (D.run a) i
    have hh : Apart (gates D (spanAt D (D.run a) i)) (turn i a) a := by
      intro j hj
      exact Function.update_of_ne (show j ≠ i from fun he => hj (by rw [he]; exact hg)) _ _
    have hw := join_whole D hi
    rw [ite_eq_left hi,sum_eq_single_of_mem _ hw,ite_eq_left hg,cut_incr D n hb hn hw hg,
      turn_twice,outer_fixed D hb hh]
    intro T ht hne
    exact ite_eq_right fun hg' => hne ((span_whole D ht hg').symm.trans (span_flip D a i))
  rw [ite_eq_right hi]
  refine sum_eq_zero fun T ht => ite_eq_right ?_
  intro hg
  have he := cut_apart D hb ht hg
  rw [turn_twice] at he
  exact hi he

theorem cut_once (hb : D.Built) (hn : Skew n) (a : Toss ι) (i : ι) :
    2 * cutCost D n R G (turn i a) i =
    pairAll (D.run a) (fun A B => skewAt D i A B * (R (A ∪ B) i *
      n A B * G (A ∪ B) (outside (D.run a) (A ∪ B)))) := by
  rw [cut_cost_flip D n R G hb hn,skew_pair]
  split
  · rw [hn (loop (D.run a) (D.right i)),union_comm (loop (D.run a) (D.right i))]
    unfold spanAt
    ring
  ring

def between (A B : Finset α) := bridge D (R (A ∪ B)) A B

theorem cut_to_pair (hb : D.Built) (hn : Skew n) :
    2 * (fair ι).law.eval (fun a => ∑ T ∈ loops (D.run a),
      internal D n (R T) T a * G T (outside (D.run a) T)) =
    (fair ι).law.eval (fun a => pairAll (D.run a)
      (fun A B => n A B * between D R A B * G (A ∪ B) (outside (D.run a) (A ∪ B)))) := by
  simp_rw [← cut_cost_sum]
  rw [Weighted.eval_sum _ univ (fun i a => cutCost D n R G a i),mul_sum]
  let F (a : Toss ι) (i : ι) : Bifun α := fun A B =>
    skewAt D i A B * (R (A ∪ B) i * n A B * G (A ∪ B) (outside (D.run a) (A ∪ B)))
  have he (i : ι) (_ : i ∈ univ) :
      2 * (fair ι).law.eval (fun a => cutCost D n R G a i) =
      (fair ι).law.eval (fun a => pairAll (D.run a) (F a i)) := by
    rw [← turn_avg i (fun a => cutCost D n R G a i),← Weighted.eval_mul]
    exact Weighted.eval_congr _ fun a _ => cut_once D n R G hb hn a i
  rw [sum_congr rfl he,← Weighted.eval_sum _ univ (fun i a => pairAll (D.run a) (F a i))]
  refine Weighted.eval_congr _ fun a _ => ?_
  rw [← pair_sum_comm (D.run a) univ (F a)]
  refine pair_congr fun A B _ _ _ => ?_
  rw [between,bridge,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by unfold F skewAt; ring

end Mott.Wind.Probe
