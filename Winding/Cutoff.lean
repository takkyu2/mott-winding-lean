module

public import Winding.GlobalIso

/-! # Two bounded sharing coefficients with a cutoff on the daughter mass -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Wind.Probe

variable {a b c δ : ℝ}

def ramp (δ a : ℝ) := min 1 (max 0 ((a - δ) / δ))
def share (δ a b : ℝ) :=
  a + b*ramp δ a*(1-ramp δ b) - a*ramp δ b*(1-ramp δ a)
def debit (δ a b : ℝ) := share δ a b - b
def steep (δ : ℝ) := 2 + 2 / δ

theorem share_sum (δ a b : ℝ) : share δ a b + share δ b a = a+b := by
  unfold share
  ring

theorem debit_skew (δ a b : ℝ) : debit δ a b = -debit δ b a := by
  unfold debit
  linarith only [share_sum δ a b]

theorem ramp_zero (hδ : 0 < δ) (ha : a ≤ δ) : ramp δ a = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hδ.le),
    min_eq_right zero_le_one]

theorem ramp_full (hδ : 0 < δ) (ha : 2*δ ≤ a) : ramp δ a = 1 := by
  have hh : 1 ≤ (a - δ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  rw [ramp,min_eq_left (hh.trans (le_max_right _ _))]

theorem share_zero (hδ : 0 < δ) (ha : a ≤ δ) (hb : 2*δ ≤ b) : share δ a b = 0 := by
  rw [share,ramp_zero hδ ha,ramp_full hδ hb]
  ring

theorem ramp_pos (δ a : ℝ) : 0 ≤ ramp δ a :=
  le_min zero_le_one (le_max_left _ _)

theorem ramp_le (δ a : ℝ) : ramp δ a ≤ 1 := min_le_left _ _

theorem share_pos (δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ share δ a b := by
  have h : ramp δ b * (1-ramp δ a) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (ramp_le _ _)) (ramp_le _ _)).trans
      (sub_le_self _ (ramp_pos _ _))
  rw [share,mul_assoc a,sub_nonneg]
  exact (mul_le_of_le_one_right ha h).trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hb (ramp_pos _ _)) (sub_nonneg.mpr (ramp_le _ _))))

theorem share_le (δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : share δ a b ≤ a+b := by
  linarith only [share_pos δ hb ha,share_sum δ a b]

theorem debit_le (δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) : |debit δ a b| ≤ 1 := by
  rw [debit,abs_le]
  constructor <;> linarith only [ha,hb,hs,share_pos δ ha hb,share_le δ ha hb]

theorem ramp_inc (hδ : 0 < δ) (hb : 0 ≤ b) :
    0 ≤ ramp δ (a+b) - ramp δ a ∧ ramp δ (a+b) - ramp δ a ≤ b/δ := by
  have hh : 0 ≤ b/δ := by positivity
  unfold ramp
  rw [show (a+b-δ)/δ = (a-δ)/δ + b/δ by ring]
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem steep_one (hδ : 0 < δ) : 1 ≤ steep δ := by
  rw [steep]
  linarith only [show (0:ℝ) ≤ 2/δ by positivity]

theorem share_move (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c ≤ 1) : |share δ (a+b) c - share δ a c| ≤ steep δ * b := by
  let d := ramp δ (a+b)-ramp δ a
  have hd : 0 ≤ d := (ramp_inc hδ hb).1
  have hu : d ≤ b/δ := (ramp_inc hδ hb).2
  have hv : 0 ≤ a*ramp δ c := mul_nonneg ha (ramp_pos _ _)
  have hw : a*ramp δ c ≤ 1 := (mul_le_of_le_one_right ha (ramp_le _ _)).trans (by linarith)
  have he : 0 ≤ c*(1-ramp δ c) := mul_nonneg hc (sub_nonneg.mpr (ramp_le _ _))
  have hf : c*(1-ramp δ c) ≤ 1 :=
    (mul_le_of_le_one_right hc (sub_le_self _ (ramp_pos _ _))).trans (by linarith)
  have ht : 0 ≤ ramp δ c * (1-ramp δ (a+b)) :=
    mul_nonneg (ramp_pos _ _) (sub_nonneg.mpr (ramp_le _ _))
  have hj : ramp δ c * (1-ramp δ (a+b)) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (ramp_le _ _)) (ramp_le _ _)).trans
      (sub_le_self _ (ramp_pos _ _))
  rw [show share δ (a+b) c - share δ a c =
    b - b*(ramp δ c * (1-ramp δ (a+b))) + (c*(1-ramp δ c))*d + (a*ramp δ c)*d by
      unfold share d; ring]
  rw [abs_le,show steep δ * b = 2*b + 2*(b/δ) by unfold steep; ring]
  constructor <;> linarith only [hd,hb,mul_nonneg hb ht,mul_le_of_le_one_right hb hj,
    mul_nonneg he hd,mul_nonneg hv hd,mul_le_of_le_one_left hd hw,
    mul_le_of_le_one_left hd hf,hu]

end Mott.Wind.Probe
