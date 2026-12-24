module

public import Winding.MobileInner

/-! # Adding the inner terms for all possible supports -/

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

theorem inner_second (hb : D.Built) (hn : Skew n) (hR : Stable R) (T : Finset α) :
    (fair ι).law.eval (fun a => flag (T ∈ loops (D.run a)) * internal D n (R a T) T a ^ 2) =
    (fair ι).law.eval (fun a => flag (T ∈ loops (D.run a)) * sameCost D n (R a T) T a +
      triSum (D.run a) T (twoJoins D n (R a T))) := by
  let S := gates D T
  simp_rw [inner_expansion,collect_centre]
  rw [Weighted.eval_add,Weighted.eval_add]
  congr 1
  unfold crossPart
  rw [Weighted.eval_sum _ S (fun i a => ∑ j ∈ S, R a T i * R a T j * innerPair D n T i j a),
    Weighted.eval_sum _ S (fun i a => ∑ j ∈ S, R a T i * R a T j * triSum (D.run a) T (centreTerm D n i j))]
  refine sum_congr rfl fun i hi => ?_
  rw [Weighted.eval_sum _ S (fun j a => R a T i * R a T j * innerPair D n T i j a),
    Weighted.eval_sum _ S (fun j a => R a T i * R a T j * triSum (D.run a) T (centreTerm D n i j))]
  exact sum_congr rfl fun j hj => inner_tri D n R hb hn hR hi hj

theorem inner_global (hb : D.Built) (hn : Skew n) (hR : Stable R) :
    (fair ι).law.eval (fun a => ∑ T ∈ loops (D.run a), internal D n (R a T) T a ^ 2) =
    (fair ι).law.eval (fun a =>
      (∑ T ∈ loops (D.run a), sameCost D n (R a T) T a) +
      triAll (D.run a) (fun A B C₀ => twoJoins D n (R a (A ∪ B ∪ C₀)) A B C₀)) := by
  let F := fun T a => flag (T ∈ loops (D.run a)) * internal D n (R a T) T a ^ 2
  let G := fun T a => flag (T ∈ loops (D.run a)) * sameCost D n (R a T) T a +
    triSum (D.run a) T (twoJoins D n (R a T))
  have he : ∑ T, (fair ι).law.eval (F T) = ∑ T, (fair ι).law.eval (G T) :=
    sum_congr rfl fun T _ => inner_second D n R hb hn hR T
  rw [← Weighted.eval_sum _ univ F,← Weighted.eval_sum _ univ G] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact Weighted.eval_congr _ fun a _ => list_to_all _ (fun T => internal D n (R a T) T a ^ 2)
  refine Weighted.eval_congr _ fun a _ => ?_
  unfold G
  rw [sum_add_distrib,tri_reindex _ (fun T => twoJoins D n (R a T)),
    list_to_all (D.run a) (fun T => sameCost D n (R a T) T a)]

end Mott.Wind.Mobile
