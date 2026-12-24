module

public import Mott.CellCost

/-! # Paying for the support of a substep by a comparison of positive kernels -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n : ℕ} [NeZero K]
  {h t w : ℝ} {B C : Matrix S S ℝ}

def Dominated (B C : Matrix S S ℝ) (w : ℝ) : Prop :=
  ∀ x y, B x y ≤ Real.exp (-(w/8)) * C x y

omit [Fintype S] in
theorem Dominated.leg_bound (hd : Dominated B C w) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hc : ∀ x y, 0 ≤ C x y) (a b : S) :
    leg B t a b ≤ Real.exp (-(w/8) * (if b = a then 0 else 1)) * leg C t a b := by
  have h := mul_le_mul_of_nonneg_left (hd a b) ht
  by_cases he : b = a
  · subst b
    simp only [leg, ite_true, mul_zero, Real.exp_zero, one_mul]
    have hw' := Real.exp_le_one_iff.mpr (by linarith : -(w/8) ≤ 0)
    exact add_le_add_right (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hc _ _) hw') ht)) _
  · simp only [leg, he, Ne.symm he, ite_false, mul_one, zero_add]
    linarith

omit [Fintype S] [NeZero K] in
theorem Dominated.row_bound (hd : Dominated B C w) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hb : ∀ x y, 0 ≤ B x y) (hc : ∀ x y, 0 ≤ C x y) (a : S) (z : Row S K) :
    rowWeight B h t a z ≤
      Real.exp (-(t * atom h z.1.val / 2 + w / 8 * outward a z)) * softened C h t a z := by
  have hp := prod_le_prod₀ (s := univ) (fun j _ => leg_nonneg hb ht a (z.2 j))
    (fun j _ => hd.leg_bound ht hw hc a (z.2 j))
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum] at hp
  unfold rowWeight softened
  refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq ?_
  simp only [outward, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem Dominated.substep (hd : Dominated B C w) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hb : ∀ x y, 0 ≤ B x y) (hc : ∀ x y, 0 ≤ C x y) (hc₀ : ∀ x, C x x = 0)
    (A : Finset S) (z : Draw S K) (hz : ∀ a, a ∉ A → z a = idle a) :
    drawWeight B h t z ≤ Real.exp (-cost h t w z) * (refMicro K A C h t).wt z := by
  have he (a : S) : refSite A C h t a (z a) = softened C h t a (z a) := by
    by_cases ha : a ∈ A
    · simp [refSite, ha]
    · rw [hz a ha]; simp [refSite, ha, softened, idle, leg, hc₀]
  have hp := prod_le_prod₀ (s := univ) (fun a _ => rowWeight_nonneg (h := h) hb ht a (z a))
    (fun a _ => hd.row_bound ht hw hb hc a (z a))
  rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, sum_add_distrib,
    ← mul_sum, ← Nat.cast_sum] at hp
  simpa only [drawWeight, refMicro, he, cost, input, jumps] using hp

omit [NeZero K] in
theorem strip_nonneg (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (z : Tape S K n) :
    0 ≤ (strip K n B h t).wt z :=
  Record.wt_nonneg (R := micro K B h t) (drawWeight_nonneg hb ht) z

theorem Dominated.strip_bound (hd : Dominated B C w) (ht : 0 ≤ t)
    (hw : w = ((n+1:ℕ):ℝ) * t) (hh : |h| ≤ 3 / 8)
    (hb : ∀ x y, 0 ≤ B x y) (hc : ∀ x y, 0 ≤ C x y) (hc₀ : ∀ x, C x x = 0)
    (z : Tape S K n) :
    (strip K n B h t).wt z ≤ Real.exp (-((active z).card * (w / 16))) *
      (refStrip K n (active z) C h t).wt z := by
  have hw' : 0 ≤ w := by rw [hw]; positivity
  have hm : (micro K B h t).Match z ↔ Linked z := Iff.rfl
  have hm' : (refMicro K (active z) C h t).Match z ↔ Linked z := Iff.rfl
  simp only [strip, refStrip, Record.block, hm, hm']
  split
  · rename_i hz
    have hp := prod_le_prod₀ (s := univ)
      (fun i _ => drawWeight_nonneg (h := h) hb ht (z i))
      (fun i _ => hd.substep ht hw' hb hc hc₀ (active z) (z i)
        (fun a ha => ((not_active.mp ha) i).1))
    rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (layer_cost hz hh ht hw)))
      (prod_nonneg fun _ _ => refMicro_nonneg hc ht _))
  · simp

end Mott
