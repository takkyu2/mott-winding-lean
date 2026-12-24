module

public import Winding.MobileGlobal

/-! # The full score square for adaptive switch fields -/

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

theorem mixed_average (hb : D.Built) (hn : Skew n) (hR : Stable R) :
    (fair ι).law.eval (fun a => ∑ T ∈ loops (D.run a), internal D n (R a T) T a *
      exterior D (R a) m (D.run a) T) =
    (fair ι).law.eval (fun a => triAll (D.run a) (inOut D n (R a) m)) := by
  have hg : Compatible R (fun a => adjacent D (R a) m) := by
    apply compatible_of _ _ hR
    intro a T i hi V
    refine sum_congr rfl fun B _ => ?_
    rw [outValue,outValue,between,between,hR a T i hi _ subset_union_left]
  have hs := cut_pair D n R _ hb hn hg
  simp_rw [fun a => one_mixed D n (R a) m (D.run a) hn] at hs
  rw [Weighted.eval_mul] at hs
  refine Eq.trans ?_ (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hs)
  refine Weighted.eval_congr _ fun a _ => sum_congr rfl fun T ht => ?_
  rw [adjacent,outer_disjoint ht]
  rfl

theorem score_square (hb : D.Built) (hn : Skew n) (hR : Stable R) :
    (fair ι).law.eval (fun a => secondTest D n (R a) m a) =
      (fair ι).law.eval (fun a => diagonal D n (R a) m a +
        triAll (D.run a) (crossValue D n (R a) m)) := by
  have he (a : Toss ι) : secondTest D n (R a) m a =
      (∑ A ∈ loops (D.run a), exterior D (R a) m (D.run a) A ^ 2) -
      2 * (∑ A ∈ loops (D.run a), internal D n (R a A) A a * exterior D (R a) m (D.run a) A) +
      ∑ A ∈ loops (D.run a), internal D n (R a A) A a ^ 2 := by
    rw [secondTest,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun A _ => by unfold Probe.score; ring
  rw [funext he,Weighted.eval_add,Weighted.eval_sub,Weighted.eval_mul,mixed_average D n R m hb hn hR,
    inner_global D n R hb hn hR,← Weighted.eval_mul,← Weighted.eval_sub,← Weighted.eval_add]
  refine Weighted.eval_congr _ fun a _ => ?_
  rw [outer_second,diagonal,cross_expansion]
  ring

end Mott.Wind.Mobile
