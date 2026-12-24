module

public import Winding.GateDet

/-! # Vanishing of the averaged product for opposite perturbations of the inputs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Function
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
variable (D : Switches ι α) {w : α → ℝ} {i : ι} {u v : α}

structure Normalized (w : α → ℝ) : Prop where
  gate : ∀ i, w (D.left i) + w (D.right i) = 2
  rest : ∀ x, (∀ i, x ≠ D.left i) → (∀ i, x ≠ D.right i) → w x = 1

omit [Fintype α] in
theorem mean_predecessor_left (hw : Normalized D w) (hg : D.Gate i u v) :
    (fair ι).law.eval (fun a => w ((D.run a).symm u)) = 1 := by
  have he (a : Toss ι) : w ((D.run a).symm u) =
      flag (a i = false) * w (D.left i) + flag (a i = true) * w (D.right i) := by
    cases h : a i
    · have hh : (D.run a).symm u = D.left i := (D.run a).symm_apply_eq.mpr (by simp [hg.left,h])
      simp [flag,hh]
    have hh : (D.run a).symm u = D.right i := (D.run a).symm_apply_eq.mpr (by simp [hg.right,h])
    simp [flag,hh]
  simp only [he,Weighted.eval_add,Weighted.eval_right,Coins.marginal,fair]
  linarith only [hw.gate i]

omit [Fintype α] in
theorem mean_predecessor_right (hw : Normalized D w) (hg : D.Gate i u v) :
    (fair ι).law.eval (fun a => w ((D.run a).symm v)) = 1 := by
  have he (a : Toss ι) : w ((D.run a).symm v) =
      flag (a i = false) * w (D.right i) + flag (a i = true) * w (D.left i) := by
    cases h : a i
    · have hh : (D.run a).symm v = D.right i := (D.run a).symm_apply_eq.mpr (by simp [hg.right,h])
      simp [flag,hh]
    have hh : (D.run a).symm v = D.left i := (D.run a).symm_apply_eq.mpr (by simp [hg.left,h])
    simp [flag,hh]
  simp only [he,Weighted.eval_add,Weighted.eval_right,Coins.marginal,fair]
  linarith only [hw.gate i]

omit [Fintype α] in
theorem mean_predecessor (hb : D.Built) (hw : Normalized D w) (c : Toss ι) (y : α) :
    (fair ι).law.eval (fun a => w ((D.run a).symm y)) = 1 := by
  obtain ⟨x,rfl⟩ := (D.run c).surjective y
  by_cases h : ∃ i, x = D.left i ∨ x = D.right i
  · obtain ⟨i,h⟩ := h
    obtain ⟨u,v,hg⟩ := hb.pair i
    have hu := mean_predecessor_left D hw hg
    have hv := mean_predecessor_right D hw hg
    rcases h with rfl|rfl
    · rw [hg.left]; split <;> assumption
    rw [hg.right]; split <;> assumption
  have hl (i) : x ≠ D.left i := fun e => h ⟨i,.inl e⟩
  have hr (i) : x ≠ D.right i := fun e => h ⟨i,.inr e⟩
  have he (a : Toss ι) : w ((D.run a).symm (D.run c x)) = 1 := by
    rw [hb.other x hl hr c a,symm_apply_apply,hw.rest x hl hr]
  simp only [he,Weighted.eval_const,Coins.total,mul_one]

theorem mean_column (hb : D.Built) (hw : Normalized D w) (c : Toss ι) (y : α) :
    ∑ x, meanTrans D w univ c x y = 0 := by
  have he (a : Toss ι) :
      ∑ x, transition (D.run a) w x y = 1 - w ((D.run a).symm y) := by
    simp only [transition,of_apply,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
      ← Equiv.eq_symm_apply]
  simp only [meanTrans,of_apply,Coins.avg_all]
  rw [← Weighted.eval_sum _ univ (fun x a => transition (D.run a) w x y)]
  simp only [he,Weighted.eval_sub,Weighted.eval_const,Coins.total,mean_predecessor D hb hw c,
    one_mul,sub_self]

theorem average_zero [Nonempty α] (hb : D.Built) (hw : Normalized D w) :
    (fair ι).law.eval (fun a => factors (D.run a) w) = 0 := by
  let c : Toss ι := fun _ => false
  rw [← Coins.avg_all _ _ c,det_avg D w hb]
  exact det_row_zero _ (mean_column D hb hw c)

theorem signed_normalized (hb : D.Built) (h : ι → ℝ) (u : ℝ) :
    Normalized D (fun x => 1 + u * signed D univ h x) := by
  refine ⟨fun i => ?_,fun x hl hr => ?_⟩
  · simp only [signed_left D hb,signed_right D hb,mem_gates,mem_univ,and_self,ite_true]
    ring
  simp [signed_other D _ _ hl hr]

theorem generating_zero [Nonempty α] (hb : D.Built) (h : ι → ℝ) (u : ℝ) :
    (fair ι).law.eval (fun a =>
      ∏ A ∈ loops (D.run a), (1 - ∏ x ∈ A, (1 + u * signed D univ h x))) = 0 :=
  average_zero D hb (signed_normalized D hb h u)

end Mott.Wind.Probe
