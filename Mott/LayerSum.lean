module

public import Mott.Layer
public import Mott.Degree
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summation over every occupation sector, also with an equal-time insertion -/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Mott

theorem sector_sum {v : ℕ → ℝ} {C : ℝ} (h : ∀ n, 0 ≤ v n)
    (h' : ∀ n, v n ≤ C * ((1 : ℝ) / 2) ^ n) :
    Summable v ∧ ∑' n, v n ≤ C * 2 := by
  have hm := hasSum_geometric_two.mul_left C
  have hs := Summable.of_nonneg_of_le h h' hm.summable
  exact ⟨hs, hasSum_le h' hs.hasSum hm⟩

variable {S E : Type} [Fintype S] [DecidableEq S] [Fintype E]
  {a b : E → S} {q h w : ℝ}

theorem layer_sum (ha : Six a) (hb : Six b) (hq : 0 ≤ q) (hq' : q ≤ 1 / 192)
    (hh : |h| ≤ 3 / 8) (hw : 128 ≤ w) :
    Summable (fun p => ∑ u, ∑ v, layer p a b q h w u v) ∧
    ∑' p, ∑ u, ∑ v, layer p a b q h w u v ≤ (2 * Real.exp w) ^ Fintype.card S * 2 := by
  refine sector_sum (fun p => ?_) (layer_sector ha hb hq hq' hh hw)
  exact sum_nonneg fun u _ => sum_nonneg fun v _ =>
    (layer_rows ha hb hq hq' hh (by linarith : 0 ≤ w)).1 u v

theorem layer_open_sum (ha : Six a) (hb : Six b) (hq : 0 ≤ q) (hq' : q ≤ 1 / 192)
    (hh : |h| ≤ 3 / 8) (hw : 128 ≤ w) (x y : S) :
    Summable (fun p => ∑ u, ∑ v, (layer p a b q h w * boson p x y) u v) ∧
    ∑' p, ∑ u, ∑ v, (layer p a b q h w * boson p x y) u v ≤
      (2 * Real.exp w) ^ Fintype.card S * 2 := by
  refine sector_sum (fun p => ?_) (fun p => layer_open_sector ha hb hq hq' hh hw p x y)
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
  rw [Matrix.mul_apply]
  exact sum_nonneg fun z _ => mul_nonneg ((layer_rows ha hb hq hq' hh
    (by linarith : 0 ≤ w)).1 u z) (boson_nonneg _ _ _ _)

end Mott
