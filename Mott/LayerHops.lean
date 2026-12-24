module

public import Mott.Cubic

/-! # Row sum of bosonic hops, including a single fixed insertion -/

@[expose] public section
noncomputable section
open Classical Matrix Finset

namespace Mott

variable {S E : Type} [Fintype S] [Fintype E] [DecidableEq S] {p : ℕ}

theorem boson_nonneg (a b : S) (u v : Occ S p) : 0 ≤ boson p a b u v := by
  simp only [boson, of_apply]; split <;> positivity

theorem boson_row (a b : S) (u : Occ S p) :
    ∑ v, boson p a b u v ≤ number u a + (number u b : ℝ) + 1 := by
  by_cases h : ∃ v, Moves a b u v
  · obtain ⟨v,hv⟩ := h
    rw [sum_eq_single v]
    · simp only [boson, of_apply, ite_eq_left hv]
      have h1 : (number v b : ℝ) ≤ number u b + 1 := by
        have hb := hv b
        exact_mod_cast (show number v b ≤ number u b + 1 by simp at hb; omega)
      have hp := Nat.cast_nonneg (α := ℝ) (number u a)
      have hvp := Nat.cast_nonneg (α := ℝ) (number v b)
      refine le_trans (b := (number u a : ℝ) + number v b) ?_ (by linarith)
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [sq_nonneg ((number u a : ℝ) - number v b)]⟩
    · intro w _ hw
      simp [boson, show ¬ Moves a b u w from fun he => hw (he.unique hv)]
    · simp
  · push Not at h
    simp [boson, h]
    positivity

/-- At most six directed edges per endpoint, also for induced subgraphs. -/
def Six (a : E → S) : Prop := ∀ x, (univ.filter fun e => a e = x).card ≤ 6

theorem Six.sum_bound {a : E → S} (h : Six a) (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ e, f (a e) ≤ 6 * ∑ x, f x := by
  calc
    _ = ∑ e, ∑ x, if a e = x then f x else 0 := by simp
    _ = ∑ x, ((univ.filter fun e => a e = x).card : ℝ) * f x := by
      rw [sum_comm]
      simp [← sum_filter]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (by exact_mod_cast h x) (hf x)

def layerHops (p : ℕ) (a b : E → S) : Matrix (Occ S p) (Occ S p) ℝ :=
  ∑ e, boson p (a e) (b e)

theorem layerHops_nonneg (a b : E → S) (u v : Occ S p) :
    0 ≤ layerHops p a b u v := by
  rw [layerHops, Matrix.sum_apply]
  exact sum_nonneg fun e _ => boson_nonneg _ _ _ _

theorem layerHops_row {a b : E → S} (ha : Six a) (hb : Six b) (u : Occ S p) :
    ∑ v, layerHops p a b u v ≤ 6 * (2 * (p : ℝ) + Fintype.card S) := by
  have hn {f : E → S} (hf : Six f) :
      ∑ e, (number u (f e) : ℝ) ≤ 6 * (p : ℝ) := by
    simpa only [← Nat.cast_sum, number_sum] using
      hf.sum_bound (fun x => (number u x : ℝ)) (fun _ => Nat.cast_nonneg _)
  have he := ha.sum_bound (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, card_univ, mul_one] at he
  simp only [layerHops, Matrix.sum_apply]
  rw [sum_comm]
  calc
    _ ≤ ∑ e, ((number u (a e) : ℝ) + number u (b e) + 1) :=
      sum_le_sum fun e _ => boson_row _ _ _
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      linarith [hn ha, hn hb]

theorem insertion_row (a b : S) (u : Occ S p) : ∑ v, boson p a b u v ≤ 2 * (p : ℝ) + 1 := by
  have hm (x : S) : (number u x : ℝ) ≤ p := by exact_mod_cast number_le u x
  linarith [boson_row a b u, hm a, hm b]

end Mott
