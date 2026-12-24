module

public import Winding.DetectBand

/-! # Taking an arbitrary finite average before bounding the resistance cost -/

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

def comparison (δ a K v G E R : ℝ) : Prop :=
  premium δ a K (6*δ) v * (G - (1+a)/K * E) ≤
    v^2 * overhead δ (1/(3*δ)) E + charge δ a K (6*δ) v * R

theorem comparison_avg {Ω : Type} (μ : Weighted Ω) (hμ : μ.total = 1)
    (G E R : Ω → ℝ)
    (h : ∀ c ∈ μ.dom, comparison δ a K v (G c) (E c) (R c)) :
    comparison δ a K v (μ.eval G) (μ.eval E) (μ.eval R) := by
  unfold comparison overhead costBound at *
  have hm := μ.eval_mono h
  simp only [Weighted.eval_mul,Weighted.eval_sub,Weighted.eval_add,
    Weighted.eval_const,hμ,mul_one] at hm
  exact hm

theorem compare_at (hδ : 0 < δ) (ha : 0 < a) (hM : 0 ≤ M) (hP : 0 < P) :
    ∃ K v b : ℝ, 0 < K ∧ 0 < v ∧ v ≤ 1 ∧ 0 < b ∧
      ∀ G E R : ℝ, P ≤ G → E ≤ M → comparison δ a K v G E R → b ≤ R := by
  obtain ⟨K,v,b,hK,hv,h1,hb,h⟩ := thresholds hδ ha (by positivity : 0 < 6*δ)
    (by positivity : 0 ≤ 1/(3*δ)) hM hP
  exact ⟨K,v,b,hK,hv,h1,hb,fun G E R hg he => h G _ E R hg le_rfl he⟩

end Mott.Wind.Detect
