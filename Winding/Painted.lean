module

public import Winding.PositiveKernel

/-! # Coordinates on singly occupied sites, with the same denominator as the long cycles -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512
variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α : ℝ}
  {A B C : Weighted S}

def touched (E : Finset (Fin p)) (q : Tip S p) (x : S) :=
  flag (q.Seen x ∧ Live q.2 E (resident q.1 x))

def blend (E : Finset (Fin p)) (q : Tip S p) (k : ℕ) (x y : S) :=
  q.member k x * q.member k y * score E q.2 (resident q.1 x) (resident q.1 y)

def brush (E : Finset (Fin p)) (q : Tip S p) (k : ℕ) (x : S) (j : Paint p) :=
  q.member k x * shade E q.2 (resident q.1 x) j

def visible (E : Finset (Fin p)) (q : Tip S p) (k : ℕ) (A B : Weighted S) :=
  A.eval fun x => B.eval (blend E q k x)

def shine (E : Finset (Fin p)) (q : Tip S p) (k m : ℕ) (Z : ℝ) (A B : Weighted S) :=
  q.scale m Z A * q.scale m Z B * visible E q k A B

def stroke (E : Finset (Fin p)) (q : Tip S p) (k m : ℕ) (Z : ℝ) (A : Weighted S)
    (j : Paint p) := q.scale m Z A * A.eval fun x => brush E q k x j

def correction (E : Finset (Fin p)) (q : Tip S p) (k m : ℕ) (Z : ℝ) (A B : Weighted S) :=
  2 * q.scaled k m Z A B - shine E q k m Z A B

theorem blend_le (E : Finset (Fin p)) (q : Tip S p) (k : ℕ) (x y : S) :
    blend E q k x y ≤ touched E q x + 2 * unsplit E q x y := by
  by_cases hx : q.Seen x ∧ Long k q.2 (resident q.1 x)
  · by_cases hy : q.Seen y ∧ Long k q.2 (resident q.1 y)
    · simp only [blend,Tip.member,flag_one hx.2,flag_one hy.2,one_mul,touched,unsplit,
        hx.1,hy.1,true_and]
      exact (score_bounds _ _ _ _).2.1
    rw [blend,show q.member k y = 0 from flag_zero hy,mul_zero,zero_mul]
    exact add_nonneg (flag_nonneg _) (mul_nonneg zero_le_two (flag_nonneg _))
  rw [blend,Tip.member,flag_zero hx,zero_mul,zero_mul]
  exact add_nonneg (flag_nonneg _) (mul_nonneg zero_le_two (flag_nonneg _))

theorem visible_le (E : Finset (Fin p)) (q : Tip S p) (k : ℕ) (A B : Weighted S) :
    visible E q k A B ≤ 2 * (q.density k A * q.density k B) := by
  have hh (x y) : blend E q k x y ≤ 2 * (q.member k x * q.member k y) := by
    rw [blend,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (score_bounds _ _ _ _).2.2
      (mul_nonneg (flag_nonneg _) (flag_nonneg _))
  refine (A.eval_mono fun x _ => B.eval_mono fun y _ => hh x y).trans_eq ?_
  simp only [B.eval_mul,A.eval_mul,A.eval_right,Tip.density]

theorem shine_le (E : Finset (Fin p)) (q : Tip S p) (h : m ≤ k) (hz : 0 < Z)
    (A B : Weighted S) : shine E q k m Z A B ≤ 2 := by
  refine (mul_le_mul_of_nonneg_left (visible_le E q k A B)
    (mul_nonneg (q.scale_pos m hz A).le (q.scale_pos m hz B).le)).trans ?_
  rw [mul_left_comm _ 2,mul_mul_mul_comm (q.scale _ _ _)]
  exact mul_le_of_le_one_right zero_le_two
    ((mul_le_of_le_one_left (q.fraction_pos k m hz B) (q.fraction_le h hz A)).trans
      (q.fraction_le h hz B))

theorem brush_product (E : Finset (Fin p)) (q : Tip S p) (k : ℕ) (x y : S) :
    ∑ j, brush E q k x j * brush E q k y j = blend E q k x y := by
  simp only [brush,mul_mul_mul_comm (q.member k x) _ (q.member k y),← mul_sum,score_gram,blend]

theorem shine_gram (E : Finset (Fin p)) (q : Tip S p) (k m : ℕ) (Z : ℝ)
    (A B : Weighted S) :
    shine E q k m Z A B = ∑ j, stroke E q k m Z A j * stroke E q k m Z B j := by
  unfold shine stroke
  simp only [mul_mul_mul_comm (q.scale m Z A) _ (q.scale m Z B),← mul_sum]
  refine congrArg (q.scale m Z A * q.scale m Z B * ·) ?_
  simp only [← A.eval_right,← B.eval_mul,← A.eval_sum,← B.eval_sum,brush_product,visible]

theorem visible_touched (E : Finset (Fin p)) (q : Tip S p) (k : ℕ)
    (ha : A.total = 1) :
    visible E q k A A ≤ A.eval (touched E q) + 2 * arcMass E q A := by
  refine (A.eval_mono fun x _ => A.eval_mono fun y _ => blend_le E q k x y).trans_eq ?_
  simp only [A.eval_add,A.eval_mul,A.const_eval ha,arcMass]

theorem shine_restore (E : Finset (Fin p)) (q : Tip S p) (h : m ≤ k) (hz : 1 ≤ Z)
    (ha : A.total = 1) (hb : B.total = 1) :
    shine E q k m Z A B - visible E q k A B ≤
      2 * ((1-q.density k A) + (1-q.density k B)) := by
  have hp := zero_lt_one.trans_le hz
  have h₁ := q.denom_le m hz ha
  have h₂ := q.denom_le m hz hb
  have hl : q.denom m Z A * q.denom m Z B ≤ 1 :=
    (mul_le_of_le_one_left (q.denom_pos _ hp _).le h₁).trans h₂
  have he : q.denom m Z A * q.denom m Z B * shine E q k m Z A B = visible E q k A B := by
    rw [shine,Tip.scale,Tip.scale,← mul_assoc,mul_mul_mul_comm (q.denom m Z A),
      mul_inv_cancel₀ (q.denom_pos m hp A).ne',mul_inv_cancel₀ (q.denom_pos m hp B).ne',
      one_mul,one_mul]
  have hu : 1-q.denom m Z A*q.denom m Z B ≤ (1-q.density k A)+(1-q.density k B) := by
    have hd (U : Weighted S) : q.density k U ≤ q.denom m Z U :=
      (q.density_mono h U).trans (le_max_left _ _)
    nlinarith only [hd A,hd B,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [← he,← one_sub_mul,mul_comm 2]
  exact (mul_le_mul_of_nonneg_left (shine_le E q h hp A B) (sub_nonneg.mpr hl)).trans
    (mul_le_mul_of_nonneg_right hu zero_le_two)

end Mott.Wind
