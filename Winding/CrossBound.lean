module

public import Winding.ShareBounds

/-! # Quadratic estimate for the full remainder after merging three cycles -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Wind.Probe

variable {a b c δ : ℝ}

theorem signed_product {p q r : ℝ} (h₁ : |p| ≤ q) (h₂ : |p| ≤ r) (x y : ℝ) :
    p * x * y ≤ q*x^2 + r*y^2 := by
  have hx := mul_le_mul_of_nonneg_right h₁ (sq_nonneg x)
  have hy := mul_le_mul_of_nonneg_right h₂ (sq_nonneg y)
  rcases le_total 0 p with hp|hp
  · rw [abs_of_nonneg hp] at hx hy
    linarith only [hx,hy,mul_nonneg hp (sq_nonneg (x-y)),mul_nonneg hp (sq_nonneg (x+y)),
      mul_nonneg hp (sq_nonneg x),mul_nonneg hp (sq_nonneg y)]
  rw [abs_of_nonpos hp] at hx hy
  linarith only [hx,hy,mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg (x+y)),
    mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg x),mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg y)]

def compound (δ a b c x z X Z : ℝ) :=
  coeff0 δ a b c*x*z - coeff1 δ a b c*x*Z - coeff1 δ a c b*z*X + coeff2 δ a b c*X*Z

theorem compound_eq (δ a b c u v X Z : ℝ) :
    compound δ a b c (X+u) (Z+v) X Z =
      coeff0 δ a b c * u * v +
      (coeff0 δ a b c - coeff1 δ a b c) * u * Z +
      (coeff0 δ a c b - coeff1 δ a c b) * v * X +
      residue δ a b c * X * Z := by
  unfold compound residue coeff0
  ring

theorem compound_le (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c ≤ 1) (x z X Z : ℝ) :
    compound δ a b c x z X Z ≤ 4 * slope δ *
      ((a+b)*(x-X)^2 + (a+c)*(z-Z)^2 + c*X^2 + b*Z^2) := by
  let u := x-X
  let v := z-Z
  have hk : 1 ≤ slope δ := slope_one hδ
  have hp : 0 ≤ slope δ := zero_le_one.trans hk
  have ha₁ : 0 ≤ a+b := add_nonneg ha hb
  have ha₂ : 0 ≤ a+c := add_nonneg ha hc
  have hs' : a+c+b ≤ 1 := by linarith
  have h₀ := coeff0_abs δ ha hb hc
  have h₀' : |coeff0 δ a b c| ≤ slope δ * (a+b) :=
    h₀.trans ((mul_le_of_le_one_right ha₁ (by linarith)).trans (le_mul_of_one_le_left ha₁ hk))
  have h₀'' : |coeff0 δ a b c| ≤ slope δ * (a+c) :=
    h₀.trans (mul_le_mul_of_nonneg_right (by linarith) ha₂)
  have h₁ := coeff_diff hδ ha hb hc hs
  have h₂ := coeff_diff hδ ha hc hb hs'
  have h₃ : |residue δ a b c| ≤ 2 * slope δ * c := by
    rw [residue_symmetric]
    exact residue_abs hδ ha hc hb hs'
  have hu := signed_product h₀' h₀'' u v
  have hv := signed_product (h₁.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ha) hp)) h₁ u Z
  have hw := signed_product (h₂.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ha) hp)) h₂ v X
  have ht := signed_product h₃ (residue_abs hδ ha hb hc hs) X Z
  have he := compound_eq δ a b c u v X Z
  rw [show X+u=x by unfold u; ring,show Z+v=z by unfold v; ring] at he
  rw [he]
  change _ ≤ 4 * slope δ * ((a+b)*u^2 + (a+c)*v^2 + c*X^2 + b*Z^2)
  linarith only [hu,hv,hw,ht,mul_nonneg (mul_nonneg hp ha₁) (sq_nonneg u),
    mul_nonneg (mul_nonneg hp ha₂) (sq_nonneg v),
    mul_nonneg (mul_nonneg hp hb) (sq_nonneg Z),mul_nonneg (mul_nonneg hp hc) (sq_nonneg X)]

end Mott.Wind.Probe
