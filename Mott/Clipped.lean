module

public import Mott.SmallMass

/-! # Clipping the denominator at the inverse of a slowly growing scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] {p : ℕ} [NeZero p] {k m : ℕ}
  {A B C : Weighted S} {x y : S} {q : Tip S p}
variable {Z : ℝ}

namespace Tip

def denom (q : Tip S p) (m : ℕ) (Z : ℝ) (A : Weighted S) :=
  max (q.density m A) Z⁻¹

def scale (q : Tip S p) (m : ℕ) (Z : ℝ) (A : Weighted S) := (q.denom m Z A)⁻¹

def fraction (q : Tip S p) (k m : ℕ) (Z : ℝ) (A : Weighted S) :=
  q.scale m Z A * q.density k A

def scaled (q : Tip S p) (k m : ℕ) (Z : ℝ) (A B : Weighted S) :=
  q.scale m Z A * q.scale m Z B * q.cross k A B

def normGap (q : Tip S p) (k m : ℕ) (Z : ℝ) (A B : Weighted S) :=
  2*q.scaled k m Z A B - q.fraction k m Z A * q.fraction k m Z B

def poor (q : Tip S p) (k : ℕ) (Z : ℝ) (A : Weighted S) :=
  flag (q.density k A < Z⁻¹)

theorem denom_pos (q : Tip S p) (m : ℕ) (hz : 0 < Z) (A : Weighted S) :
    0 < q.denom m Z A := lt_max_of_lt_right (inv_pos.mpr hz)

theorem denom_le (q : Tip S p) (m : ℕ) (hz : 1 ≤ Z) (ha : A.total = 1) :
    q.denom m Z A ≤ 1 := max_le (q.density_le m ha) (inv_le_one_of_one_le₀ hz)

theorem scale_pos (q : Tip S p) (m : ℕ) (hz : 0 < Z) (A : Weighted S) :
    0 < q.scale m Z A := inv_pos.mpr (q.denom_pos m hz A)

theorem scale_le (q : Tip S p) (m : ℕ) (hz : 0 < Z) (A : Weighted S) :
    q.scale m Z A ≤ Z := by
  rw [scale,inv_le_comm₀ (q.denom_pos _ hz _) hz]
  exact le_max_right _ _

theorem fraction_pos (q : Tip S p) (k m : ℕ) (hz : 0 < Z) (A : Weighted S) :
    0 ≤ q.fraction k m Z A := mul_nonneg (q.scale_pos m hz A).le (q.density_pos k A)

theorem fraction_le (q : Tip S p) (h : m ≤ k) (hz : 0 < Z) (A : Weighted S) :
    q.fraction k m Z A ≤ 1 := by
  rw [fraction,scale,inv_mul_le_iff₀ (q.denom_pos m hz A),mul_one]
  exact (q.density_mono h A).trans (le_max_left _ _)

theorem fraction_ge (q : Tip S p) (k m : ℕ) (hz : 1 ≤ Z) (ha : A.total = 1) :
    q.density k A ≤ q.fraction k m Z A := by
  rw [fraction,scale]
  exact le_mul_of_one_le_left (q.density_pos k A)
    (one_le_inv₀ (q.denom_pos m (zero_lt_one.trans_le hz) A) |>.mpr (q.denom_le m hz ha))

theorem fraction_sq (q : Tip S p) (h : m ≤ k) (hz : 0 < Z) (A : Weighted S) :
    (1-q.fraction k m Z A)^2 ≤
      q.poor k Z A + Z^2*(q.density m A - q.density k A)^2 := by
  by_cases he : q.density k A < Z⁻¹
  · rw [poor,flag_one he]
    exact (pow_le_one₀ (sub_nonneg.mpr (q.fraction_le h hz A))
      (sub_le_self _ (q.fraction_pos k m hz A))).trans (le_add_of_nonneg_right (by positivity))
  have hd : q.denom m Z A = q.density m A :=
    max_eq_left ((le_of_not_gt he).trans (q.density_mono h A))
  have hu : 1-q.fraction k m Z A =
      q.scale m Z A * (q.density m A - q.density k A) := by
    rw [mul_sub,fraction,← hd,scale,inv_mul_cancel₀ (q.denom_pos m hz A).ne']
  rw [poor,flag_zero he,zero_add,hu,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (q.scale_pos _ hz _).le
    (q.scale_le _ hz _) _) (sq_nonneg _)

theorem normGap_eq (q : Tip S p) (k m : ℕ) (Z : ℝ) (A B : Weighted S) :
    q.normGap k m Z A B = q.scale m Z A * q.scale m Z B * q.gap k A B := by
  unfold normGap scaled gap fraction; ring

theorem scaled_pos (q : Tip S p) (k m : ℕ) (hz : 0 < Z) (A B : Weighted S) :
    0 ≤ q.scaled k m Z A B := mul_nonneg (mul_nonneg (q.scale_pos _ hz _).le
      (q.scale_pos _ hz _).le) (q.cross_pos _ _ _)

theorem scaled_le (q : Tip S p) (h : m ≤ k) (hz : 0 < Z) (A B : Weighted S) :
    q.scaled k m Z A B ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (q.cross_le k A B) (mul_nonneg
    (q.scale_pos m hz A).le (q.scale_pos m hz B).le)).trans ?_
  rw [mul_mul_mul_comm]
  exact (mul_le_of_le_one_left (q.fraction_pos _ _ hz B) (q.fraction_le h hz A)).trans
    (q.fraction_le h hz B)

theorem scaled_symm (q : Tip S p) (k m : ℕ) (Z : ℝ) (A B : Weighted S) :
    q.scaled k m Z A B = q.scaled k m Z B A := by
  rw [scaled,scaled,cross_symm,mul_comm (q.scale _ _ _)]

theorem restore (q : Tip S p) (h : m ≤ k) (hz : 1 ≤ Z) (ha : A.total = 1) (hb : B.total = 1) :
    q.scaled k m Z A B - q.cross k A B ≤ (1-q.density k A) + (1-q.density k B) := by
  have hp := zero_lt_one.trans_le hz
  have h₁ := q.denom_le m hz ha
  have h₂ := q.denom_le m hz hb
  have hl : q.denom m Z A * q.denom m Z B ≤ 1 :=
    (mul_le_of_le_one_left (q.denom_pos _ hp _).le h₁).trans h₂
  have he : q.denom m Z A * q.denom m Z B * q.scaled k m Z A B = q.cross k A B := by
    rw [scaled,scale,scale,← mul_assoc,mul_mul_mul_comm (q.denom m Z A),
      mul_inv_cancel₀ (q.denom_pos m hp A).ne',mul_inv_cancel₀ (q.denom_pos m hp B).ne',
      one_mul,one_mul]
  have hu : 1-q.denom m Z A*q.denom m Z B ≤ (1-q.density k A)+(1-q.density k B) := by
    have hd (U : Weighted S) : q.density k U ≤ q.denom m Z U :=
      (q.density_mono h U).trans (le_max_left _ _)
    nlinarith only [hd A,hd B,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [← he,← one_sub_mul]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hl) (q.scaled_le h hp A B)).trans hu

end Tip
end Mott
