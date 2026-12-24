module

public import Winding.Painted

/-! # Extending the local comparison to the marked count kernel -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512
variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α : ℝ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S}

theorem gram_difference_two {ι : Type} [Fintype ι] (x y z : ι → ℝ)
    (hz : ∑ i, z i * z i ≤ 2) :
    ((∑ i, x i*z i) - (∑ i, y i*z i))^2 ≤
      2*((∑ i, x i*x i) + (∑ i, y i*y i) - 2*(∑ i, x i*y i)) := by
  have hu := sum_mul_sq_le_sq_mul_sq univ (fun i => x i-y i) z
  have hl : ∑ i, z i ^ 2 ≤ 2 := by simpa only [sq] using hz
  refine le_trans ?_ ((hu.trans (mul_le_mul_of_nonneg_left hl
    (sum_nonneg (fun _ _ => sq_nonneg _)))).trans_eq ?_)
  · simp only [sub_mul,sum_sub_distrib,le_refl]
  rw [mul_comm _ 2]
  congr 1
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem shade_compare (E : Finset (Fin p)) (q : Tip S p) (h : m ≤ k) (hz : 0 < Z)
    (A B C : Weighted S) :
    (shine E q k m Z A C - shine E q k m Z B C)^2 ≤ 2*(
      q.normGap k m Z A A + q.normGap k m Z B B - 2*q.normGap k m Z A B
        - correction E q k m Z A A - correction E q k m Z B B + 2*correction E q k m Z A B
        + 2*(1-q.fraction k m Z A)^2 + 2*(1-q.fraction k m Z B)^2) := by
  have hs : (shine E q k m Z A C - shine E q k m Z B C)^2 ≤
      2 * (shine E q k m Z A A + shine E q k m Z B B - 2*shine E q k m Z A B) := by
    simp only [shine_gram]
    exact gram_difference_two _ _ _ (by rw [← shine_gram]; exact shine_le _ _ h hz _ _)
  unfold Tip.normGap correction
  nlinarith only [hs,sq_nonneg (2-q.fraction k m Z A-q.fraction k m Z B)]

def goodCorrection (Q : Weighted (Tip S p × ι)) (E : Finset (Fin p))
    (k m : ℕ) (Z η : ℝ) (A B : ι → Weighted S) :=
  |Q.eval (fun z => correction E z.1 k m Z (A z.2) (B z.2))| ≤ η

def shineMean (Q : Weighted (Tip S p × ι)) (E : Finset (Fin p))
    (k m : ℕ) (Z : ℝ) (A B : ι → Weighted S) :=
  Q.eval (fun z => shine E z.1 k m Z (A z.2) (B z.2))

theorem shine_adjacent (ha : Settled Q k m Z η A) (hb : Settled Q k m Z η B)
    (hg : gapOK Q k m Z η A B) (h : m ≤ k) (hz : 1 ≤ Z) (hq : Q.total = 1)
    (hp : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (C : ι → Weighted S)
    (aa : goodCorrection Q E k m Z η A A) (bb : goodCorrection Q E k m Z η B B)
    (ab : goodCorrection Q E k m Z η A B) :
    |shineMean Q E k m Z A C - shineMean Q E k m Z B C| ≤ 3*α := by
  refine Q.eval_cs hq ?_ (by positivity)
  have hu := Q.eval_mono fun z _ => shade_compare E z.1 h (zero_lt_one.trans_le hz)
    (A z.2) (B z.2) (C z.2)
  simp only [Q.eval_mul,Q.eval_sub,Q.eval_add] at hu
  have hn := (abs_nonneg _).trans ha.above
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hz (n := 2)) hn
  linarith only [hu,ha.normalized h hz,hb.normalized h hz,hh,he,hn,
    (abs_le.mp ha.scaled).2,(abs_le.mp hb.scaled).2,(abs_le.mp hg).1,
    (abs_le.mp aa).1,(abs_le.mp bb).1,(abs_le.mp ab).2]

theorem visible_recovered (ha : Settled Q k m Z η A) (hb : Settled Q k m Z η B)
    (h : m ≤ k) (hz : 1 ≤ Z) (hq : Q.total = 1)
    (aa : goodCorrection Q E k m Z η A A)
    (hc : |shineMean Q E k m Z A A - shineMean Q E k m Z B A| ≤ α) :
    1 - 2*η - α - 4*scarcity Q k A - 2*scarcity Q k B ≤
      Q.eval (fun z => visible E z.1 k (B z.2) (A z.2)) := by
  have hu := Q.eval_mono fun z _ => shine_restore E z.1 h hz (hb.total z.2) (ha.total z.2)
  rw [Q.eval_sub,Q.eval_mul,Q.eval_add] at hu
  have hd := ha.diagonal hz hq
  have hl := (abs_le.mp aa).2
  simp only [correction,Q.eval_sub,Q.eval_mul] at hl
  unfold covMass scarcity shineMean at *
  linarith only [hd,hu,hl,(abs_le.mp hc).2]

end Mott.Wind
