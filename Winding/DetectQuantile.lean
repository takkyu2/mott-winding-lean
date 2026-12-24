module

public import Winding.DetectSpool

/-! # A quantile criterion independent of the tails of the resistance cost -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}
variable {χ : Finset α → ℝ} {J M P : ℝ}

def blocked (M G E : ℝ) := G * flag (M < E)

def quantile (δ a P M v b : ℝ) : Prop :=
  0 < v ∧ 0 < b ∧ ∀ G E R : ℝ, G ≤ 1 → 0 ≤ R →
    (∀ K, 0 < K → v ≤ 1 → comparison δ a K v G E R) →
    b * (G - blocked M G E - P) ≤ R

theorem quantile_exists (hδ : 0 < δ) (ha : 0 < a) (hM : 0 ≤ M) (hP : 0 < P) :
    ∃ v b, quantile δ a P M v b := by
  obtain ⟨K,v,b,hK,hv,h1,hb,h⟩ := compare_at hδ ha hM hP
  refine ⟨v,b,hv,hb,?_⟩
  intro G E R hg hr he
  by_cases hm : M < E
  · rw [blocked,flag_one hm,mul_one,sub_self,zero_sub]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hb.le (neg_nonpos.mpr hP.le)) hr
  rw [blocked,flag_zero hm,mul_zero,sub_zero]
  by_cases hp : P ≤ G
  · refine le_trans (mul_le_of_le_one_right hb.le (by linarith only [hg,hP]))
      (h _ _ _ hp (le_of_not_gt hm) (he K hK h1))
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos hb.le
    (sub_nonpos.mpr (le_of_not_ge hp))) hr

theorem integrate_hit {Ω : Type} (μ : Weighted Ω) (hμ : μ.total = 1)
    (G X R : Ω → ℝ)
    (hg : ∀ c ∈ μ.dom, b * (G c - X c - P) ≤ R c) :
    b * (μ.eval G - μ.eval X - P) ≤ μ.eval R := by
  have hi := μ.eval_mono hg
  rwa [Weighted.eval_mul,Weighted.eval_sub,Weighted.eval_sub,Weighted.eval_const,hμ,mul_one] at hi

end Mott.Wind.Detect
