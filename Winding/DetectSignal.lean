module

public import Winding.DetectScale

/-! # The finite-circuit probability bound with averaged costs -/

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

theorem thresholds (hδ : 0 < δ) (ha : 0 < a) (hw : 0 < w)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 < P) :
    ∃ K v b : ℝ, 0 < K ∧ 0 < v ∧ v ≤ 1 ∧ 0 < b ∧
      ∀ (G I E R : ℝ), P ≤ G → I ≤ J → E ≤ M →
        premium δ a K w v * (G - (1+a)/K * E) ≤
          v^2 * overhead δ I E + charge δ a K w v * R → b ≤ R := by
  obtain ⟨K,hK,hk⟩ := choose_K ha hM hP
  obtain ⟨v,hv,h1,ht⟩ := choose_v hδ ha hK hw hJ hM hP
  have hg := premium_pos hδ ha hK hw hv
  have hc := charge_pos hδ ha hK hw hv
  refine ⟨K,v,premium δ a K w v * (P/4) / charge δ a K w v,
    hK,hv,h1,by positivity,?_⟩
  intro G I E R hG hI hE hl
  have he : P/2 ≤ G - (1+a)/K * E := by
    linarith only [hG,hk,mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (1+a)/K)]
  rw [div_le_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left he hg.le,hl,
    (mul_le_mul_of_nonneg_left (overhead_mono hδ hI hE) (sq_nonneg v)).trans ht]

theorem probability_bound (hδ : 0 < δ) (ha : 0 < a) (hw : 0 < w)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hP : 0 < P) :
    ∃ v b : ℝ, 0 < v ∧ 0 < b ∧
      ∀ {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
        (D : Switches ι α) (q ρ : α → ℝ) (χ : Finset α → ℝ) (p : α) (L : ℝ),
        D.Built → Screen D p ρ δ χ → Distribution ρ → 0 < L →
        P ≤ opportunity D q ρ χ p a w L → motion D χ p ≤ J → spread D q χ p L ≤ M →
        b ≤ probability D q ρ δ v L := by
  obtain ⟨K,v,b,hK,hv,h1,hb,h⟩ := thresholds hδ ha hw hJ hM hP
  refine ⟨v,b,hv,hb,?_⟩
  intro α ι _ _ _ D q ρ χ p L hD hs hρ hL he hi hm
  exact h _ _ _ _ he hi hm (linear_bound D q hD hs hL ha hK hw hρ hδ hv h1)

end Mott.Wind.Detect
