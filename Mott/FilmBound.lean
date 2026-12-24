module

public import Mott.Film

/-! # Uniform bound for any prescribed spacetime support
Closed and open activities are bounded by exactly the same expression. -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {h t w : ℝ} {B C : Matrix S S ℝ}

def supportSum (K : ℕ) [NeZero K] (n : ℕ) (B : Matrix S S ℝ) (h t : ℝ)
    (g : Join S) (A : Finset (Cell S m)) : ℝ :=
  ∑ z : Film S K n m, if support z = A then filmWeight B h t g z else 0

theorem support_sum_le (hd : Dominated B C w) (ht : 0 ≤ t)
    (hw : w = ((n+1:ℕ):ℝ) * t) (hw' : 512 ≤ w) (hh : |h| ≤ 3 / 8)
    (hb : ∀ x y, 0 ≤ B x y) (hc : ∀ x y, 0 ≤ C x y) (hc₀ : ∀ x, C x x = 0)
    (hcs : ∀ x, ∑ y, C x y ≤ 1 / 256) (A : Finset (Cell S m)) {g : Join S} (hg : Mild g) :
    supportSum K n B h t g A ≤ Real.exp (-(w / 32) * A.card) := by
  let f := fun (j : Fin (m+1)) (z : Tape S K n) =>
    if active z = face A j then mark z * (strip K n B h t).wt z else 0
  have hf (j : Fin (m+1)) (z : Tape S K n) : 0 ≤ f j z := by
    dsimp [f]
    split
    · exact mul_nonneg (zero_le_one.trans (mark_ge _)) (strip_nonneg hb ht z)
    · exact le_rfl
  calc
    _ ≤ ∑ z : Film S K n m, ∏ j, f j (z j) := by
      refine sum_le_sum fun z _ => ?_
      simp only [f, prod_ite_zero, mem_univ, true_implies, ← support_eq]
      split
      · exact marked_product hb ht hg z
      · exact le_rfl
    _ = ∏ j, ∑ z, f j z := (Fintype.prod_sum f).symm
    _ ≤ ∏ j, Real.exp (-(w / 32) * (face A j).card) := by
      refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hf _ _) fun j _ => ?_
      refine le_trans ?_ (strip_marked (K := K) hd ht hw hw' hh hb hc hc₀ hcs (face A j))
      exact sum_le_sum fun z _ => by
        dsimp only [f]
        split
        · rename_i he; simp only [mark, he, beginTape, le_refl]
        · exact le_rfl
    _ = _ := by rw [← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, face_sum]

theorem tilted_support {L : ℕ} (hL : 2 ≤ L) {r a : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ rateRadius w) (i : Axis) (ha : |a| ≤ 3)
    (ht : 0 ≤ t) (hw : w = ((n+1:ℕ):ℝ) * t) (hw' : 512 ≤ w) (hh : |h| ≤ 3 / 8)
    (A : Finset (Cell (Site L) m)) {g : Join (Site L)} (hg : Mild g) :
    supportSum K n (tiltedRates L r i a) h t g A ≤ Real.exp (-(w / 32) * A.card) := by
  apply support_sum_le (tilted_dominated L hr hr' i ha) ht hw hw' hh (tilted_nonneg hr i a)
    (traffic_nonneg (fun _ => by norm_num)) (traffic_diag hL _) _ A hg
  intro x
  exact (cubicRates_sum (by norm_num : (0:ℝ) ≤ 1 / 1536) x).trans (by norm_num)

theorem cubic_support {L : ℕ} (hL : 2 ≤ L) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (ht : 0 ≤ t) (hw : w = ((n+1:ℕ):ℝ) * t) (hw' : 512 ≤ w) (hh : |h| ≤ 3 / 8)
    (A : Finset (Cell (Site L) m)) {g : Join (Site L)} (hg : Mild g) :
    supportSum K n (cubicRates L r) h t g A ≤ Real.exp (-(w / 32) * A.card) := by
  simpa only [tilted_zero] using tilted_support (K := K) hL hr hr' 0
    (by norm_num : |(0:ℝ)| ≤ 3) ht hw hw' hh A hg

end Mott
