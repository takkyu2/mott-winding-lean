module

public import Winding.LocalIsometry
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Replacing two cycles by a single cycle with an arbitrary external test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


def parts (U : Finset (Finset α)) (F : Finset (Finset α) → Finset (Finset α) → ℝ) :=
  ∑ V ∈ U.powerset, F V (U \ V)

omit [Fintype α] in
theorem parts_empty (F : Finset (Finset α) → Finset (Finset α) → ℝ) :
    parts ∅ F = F ∅ ∅ := by simp [parts]

omit [Fintype α] in
theorem parts_insert (ha : A ∉ U) (F : Finset (Finset α) → Finset (Finset α) → ℝ) :
    parts (insert A U) F =
      parts U (fun V W => F V (insert A W) + F (insert A V) W) := by
  unfold parts
  rw [sum_powerset_insert ha,sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun V hv => ?_
    have hn := notMem_mono (mem_powerset.mp hv) ha
    congr 1
    ext D
    by_cases hd : D = A <;> simp [hd,hn]
  refine sum_congr rfl fun V _ => ?_
  congr 1
  ext D
  by_cases hd : D = A <;> simp [hd,ha]

variable (D : Switches ι α) (h : ι → ℝ)
  (G : Finset (Finset α) → ℝ)

def replaced (U V : Finset (Finset α)) :=
  (oneShare D h U - twoShare D h U) * G V

theorem replace_mean (hb : D.Built) :
    (fair ι).law.eval (fun a => parts (loops (D.run a)) (replaced D h G)) = 0 := by
  let F := fun U => oneShare D h U - twoShare D h U
  have he (T : Finset α) :
      (fair ι).law.eval (fun a => boxed T F (D.run a)) = 0 := by
    have eq (f : Perm α) :
        boxed T F f = boxed T (oneShare D h) f - boxed T (twoShare D h) f := by
      simp only [boxed,F]
      split <;> simp
    simp_rw [eq]
    rw [Weighted.eval_sub,local_isometry D h hb,sub_self]
  have eq (f : Perm α) :
      parts (loops f) (replaced D h G) =
        ∑ T : Finset α, boxed T F f * G (outside f T) := by
    rw [parts,← sealed_sum]
    refine sum_congr rfl fun T _ => ?_
    simp only [boxed,replaced,F,ite_mul,zero_mul]
  simp_rw [eq]
  rw [Weighted.eval_sum _ _ (fun T a => boxed T F (D.run a) * G (outside (D.run a) T))]
  exact sum_eq_zero fun T _ => external_zero D T F G hb (he T)

end Mott.Wind.Probe
