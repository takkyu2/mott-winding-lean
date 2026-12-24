module

public import Winding.ThreeCross

/-! # The second moment of the probe, including all three-cycle terms -/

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

variable (m : Bifun α)

theorem list_to_all (f : Perm α) (F : Finset α → ℝ) :
    ∑ A ∈ loops f, F A = ∑ T, flag (T ∈ loops f) * F T := by
  simp only [flag,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem inner_global (hb : D.Built) (hn : Skew n) :
    (fair ι).law.eval (fun a => ∑ T ∈ loops (D.run a), internal D n (R T) T a ^ 2) =
    (fair ι).law.eval (fun a =>
      (∑ T ∈ loops (D.run a), sameCost D n (R T) T a) +
      triAll (D.run a) (fun A B C₀ => twoJoins D n (R (A ∪ B ∪ C₀)) A B C₀)) := by
  let F := fun T a => flag (T ∈ loops (D.run a)) * internal D n (R T) T a ^ 2
  let G := fun T a => flag (T ∈ loops (D.run a)) * sameCost D n (R T) T a +
    triSum (D.run a) T (twoJoins D n (R T))
  have he : ∑ T, (fair ι).law.eval (F T) = ∑ T, (fair ι).law.eval (G T) :=
    sum_congr rfl fun T _ => inner_second D n (R T) hb hn T
  rw [← Weighted.eval_sum _ univ F,← Weighted.eval_sum _ univ G] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact Weighted.eval_congr _ fun a _ => list_to_all _ (fun T => internal D n (R T) T a ^ 2)
  refine Weighted.eval_congr _ fun a _ => ?_
  unfold G
  rw [sum_add_distrib,tri_reindex _ (fun T => twoJoins D n (R T)),
    list_to_all (D.run a) (fun T => sameCost D n (R T) T a)]

def secondTest (a : Toss ι) :=
  ∑ A ∈ loops (D.run a), score D n R m a A ^ 2

def diagonal (a : Toss ι) :=
  pairAll (D.run a) (fun A B => outValue D R m A B ^ 2) +
  ∑ A ∈ loops (D.run a), sameCost D n (R A) A a

theorem score_square (hb : D.Built) (hn : Skew n) :
    (fair ι).law.eval (secondTest D n R m) =
      (fair ι).law.eval (fun a => diagonal D n R m a +
        triAll (D.run a) (crossValue D n R m)) := by
  have he (a : Toss ι) : secondTest D n R m a =
      (∑ A ∈ loops (D.run a), exterior D R m (D.run a) A ^ 2) -
      2 * (∑ A ∈ loops (D.run a), internal D n (R A) A a * exterior D R m (D.run a) A) +
      ∑ A ∈ loops (D.run a), internal D n (R A) A a ^ 2 := by
    rw [secondTest,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun A _ => by unfold score; ring
  rw [funext he,Weighted.eval_add,Weighted.eval_sub,Weighted.eval_mul,mixed_average D n R m hb hn,
    inner_global D n R hb hn,← Weighted.eval_mul,← Weighted.eval_sub,← Weighted.eval_add]
  refine Weighted.eval_congr _ fun a _ => ?_
  rw [outer_second,diagonal,cross_expansion]
  ring

end Mott.Wind.Probe
