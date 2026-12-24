module

public import Winding.Cutoff

/-! # Two cancellation estimates for the three-cycle coefficients -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Wind.Probe

variable {a b c δ : ℝ}

def slope (δ : ℝ) := 1 + steep δ
def coeff0 (δ a b c : ℝ) := share δ a b * share δ a c
def coeff1 (δ a b c : ℝ) := debit δ a b * share δ (a+b) c
def coeff2 (δ a b c : ℝ) := debit δ (a+c) b * debit δ (a+b) c
def residue (δ a b c : ℝ) :=
  coeff0 δ a b c - coeff1 δ a b c - coeff1 δ a c b + coeff2 δ a b c

theorem slope_one (hδ : 0 < δ) : 1 ≤ slope δ :=
  le_add_of_nonneg_right (zero_le_one.trans (steep_one hδ))

theorem share_abs (δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    |share δ a b| ≤ 1 := (abs_of_nonneg (share_pos _ ha hb)).le.trans
      ((share_le _ ha hb).trans hs)

theorem coeff0_abs (δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |coeff0 δ a b c| ≤ (a+b)*(a+c) := by
  rw [coeff0,abs_mul,abs_of_nonneg (share_pos _ ha hb),abs_of_nonneg (share_pos _ ha hc)]
  exact mul_le_mul (share_le _ ha hb) (share_le _ ha hc) (share_pos _ ha hc) (add_nonneg ha hb)

theorem coeff_diff (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c ≤ 1) :
    |coeff0 δ a b c - coeff1 δ a b c| ≤ slope δ * b := by
  rw [show coeff0 δ a b c - coeff1 δ a b c =
    b * share δ a c - debit δ a b * (share δ (a+b) c - share δ a c)
      by unfold coeff0 coeff1 debit; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hb,slope,add_mul,one_mul]
  exact add_le_add (mul_le_of_le_one_right hb (share_abs δ ha hc (by linarith)))
    ((mul_le_of_le_one_left (abs_nonneg _) (debit_le δ ha hb (by linarith))).trans
      (share_move hδ ha hb hc hs))

theorem coeff_diff' (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c ≤ 1) :
    |coeff2 δ a b c - coeff1 δ a c b| ≤ slope δ * b := by
  rw [show coeff2 δ a b c - coeff1 δ a c b =
    share δ (a+c) b * (share δ (a+b) c - share δ a c) - b * debit δ (a+b) c
      by unfold coeff1 coeff2 debit; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hb,slope,add_mul,one_mul,add_comm b]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _)
    (share_abs δ (add_nonneg ha hc) hb (by linarith))).trans (share_move hδ ha hb hc hs))
    (mul_le_of_le_one_right hb (debit_le δ (add_nonneg ha hb) hc hs))

theorem residue_symmetric (δ a b c : ℝ) :
    residue δ a b c = residue δ a c b := by unfold residue coeff0 coeff2; ring

theorem residue_abs (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c ≤ 1) :
    |residue δ a b c| ≤ 2 * slope δ * b := by
  rw [show residue δ a b c = (coeff0 δ a b c - coeff1 δ a b c) +
    (coeff2 δ a b c - coeff1 δ a c b) by unfold residue; ring]
  exact (abs_add_le _ _).trans ((add_le_add (coeff_diff hδ ha hb hc hs)
    (coeff_diff' hδ ha hb hc hs)).trans_eq (by ring))

end Mott.Wind.Probe
