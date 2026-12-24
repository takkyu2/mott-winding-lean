module

public import Winding.CycleAffine
public import Winding.ProbeDual
public import Mott.Sample

/-! # Affine averaging when a pair of columns has a fixed sum -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Function
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] in
theorem fair_one (i : ι) (S : Finset ι) (f : Toss ι → ℝ) (c : Toss ι) :
    (fair ι).avg (insert i S) f c =
      (1/2:ℝ) * (fair ι).avg S f (update c i false) +
      (1/2:ℝ) * (fair ι).avg S f (update c i true) := by
  let g := (fair ι).avg S f
  have hx (a : Toss ι) : mix {i} c a = update c i (a i) := by
    funext j
    by_cases hj : j = i
    · simp [hj,mix]
    simp [mix,hj]
  have he (a : Toss ι) : g (mix {i} c a) =
      flag (a i = false) * g (update c i false) + flag (a i = true) * g (update c i true) := by
    rw [hx]
    cases h : a i <;> simp [flag]
  rw [← Coins.avg_step,Coins.avg,Weighted.eval_congr _ (fun a _ => he a),
    Weighted.eval_add,Weighted.eval_right,Weighted.eval_right,Coins.marginal,Coins.marginal]
  rfl

theorem det_one_column {P Q Z : Matrix α α ℝ} {u : α}
    (he : ∀ x y, y ≠ u → Q x y = P x y)
    (hz : ∀ x y, Z x y = (1/2:ℝ)*P x y + (1/2:ℝ)*Q x y) :
    Z.det = (1/2:ℝ)*P.det + (1/2:ℝ)*Q.det := by
  have h₁ : P.updateCol u (fun x => Q x u) = Q := by
    ext x y
    by_cases hy : y = u
    · subst y
      rw [updateCol_self]
    rw [updateCol_ne hy,he x y hy]
  have h₂ : Z = P.updateCol u ((1/2:ℝ) • (fun x => P x u) + (1/2:ℝ) • (fun x => Q x u)) := by
    ext x y
    rw [hz]
    by_cases hy : y = u
    · subst y
      simp only [updateCol_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [updateCol_ne hy,he x y hy]
    ring
  rw [h₂,det_updateCol_add,det_updateCol_smul,det_updateCol_smul,updateCol_eq_self,h₁]

theorem det_midpoint {P Q Z : Matrix α α ℝ} {u v : α} (hu : u ≠ v)
    (he : ∀ x y, y ≠ u → y ≠ v → Q x y = P x y)
    (hs : ∀ x, Q x u + Q x v = P x u + P x v)
    (hz : ∀ x y, Z x y = (1/2:ℝ)*P x y + (1/2:ℝ)*Q x y) :
    Z.det = (1/2:ℝ)*P.det + (1/2:ℝ)*Q.det := by
  rw [← det_updateCol_add_self Z hu,← det_updateCol_add_self P hu,
    ← det_updateCol_add_self Q hu]
  refine det_one_column (u := v) ?_ ?_
  · intro x y hy
    by_cases hn : y = u
    · subst y
      rw [updateCol_self,updateCol_self,hs]
    rw [updateCol_ne hn,updateCol_ne hn,he x y hn hy]
  intro x y
  by_cases hn : y = u
  · subst y
    rw [updateCol_self,updateCol_self,updateCol_self,hz,hz]
    ring
  rw [updateCol_ne hn,updateCol_ne hn,updateCol_ne hn,hz]

end Mott.Wind.Probe
