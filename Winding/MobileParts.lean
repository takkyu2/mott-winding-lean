module

public import Winding.MobileCut

/-! # Integration by parts with coefficients reading some switch values -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a : Toss ι} {p : α}
  (D : Switches ι α) (n : Bifun α)
  (R : Toss ι → Finset α → ι → ℝ)
  (G : Toss ι → Finset α → Finset (Finset α) → ℝ)
  (m : Bifun α) (F : Finset α → ℝ)

theorem cut_pair (hb : D.Built) (hn : Skew n) (hg : Compatible R G) :
    2 * (fair ι).law.eval (fun a => ∑ T ∈ loops (D.run a),
      internal D n (R a T) T a * G a T (outside (D.run a) T)) =
    (fair ι).law.eval (fun a => pairAll (D.run a)
      (fun A B => n A B * between D (R a) A B * G a (A ∪ B) (outside (D.run a) (A ∪ B)))) := by
  simp_rw [← cut_cost_sum]
  rw [Weighted.eval_sum _ univ (fun i a => cutCost D n (R a) (G a) a i),mul_sum]
  let H (a : Toss ι) (i : ι) : Bifun α := fun A B =>
    skewAt D i A B * (R a (A ∪ B) i * n A B * G a (A ∪ B) (outside (D.run a) (A ∪ B)))
  have he (i : ι) (_ : i ∈ univ) :
      2 * (fair ι).law.eval (fun a => cutCost D n (R a) (G a) a i) =
      (fair ι).law.eval (fun a => pairAll (D.run a) (H a i)) := by
    rw [← turn_avg i (fun a => cutCost D n (R a) (G a) a i),← Weighted.eval_mul]
    exact Weighted.eval_congr _ fun a _ => cut_once D n R G hb hn hg a i
  rw [sum_congr rfl he,← Weighted.eval_sum _ univ (fun i a => pairAll (D.run a) (H a i))]
  refine Weighted.eval_congr _ fun a _ => ?_
  rw [← pair_sum_comm (D.run a) univ (H a)]
  refine pair_congr fun A B _ _ _ => ?_
  rw [between,bridge,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by unfold H skewAt; ring

theorem by_parts (hb : D.Built) (hn : Skew n) (h : Stable R) :
    2 * (fair ι).law.eval (fun a => testing D n (R a) m F a) =
      (fair ι).law.eval (fun a => pairAll (D.run a) (fun A B =>
        (m A B * F A - m B A * F B - n A B * F (A ∪ B)) * between D (R a) A B)) := by
  have hc : Compatible R (fun _ A _ => F A) :=
    compatible_of _ _ h (fun _ _ _ _ _ => rfl)
  unfold testing
  conv_lhs => simp only [Probe.score,sub_mul,sum_sub_distrib]
  rw [Weighted.eval_sub,mul_sub,cut_pair D n R _ hb hn hc,← Weighted.eval_mul,← Weighted.eval_sub]
  refine Weighted.eval_congr _ fun a _ => ?_
  rw [ext_pair,← pair_sub]
  exact pair_congr fun _ _ _ _ _ => by ring

end Mott.Wind.Mobile
