module

public import Winding.VoltageVariation

/-! # Bounded probes normalized by the energy of the parent support -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (d : α → ℝ)
  {a c : Toss ι} {C₀ : Finset α}

variable {L : ℝ}

def scale (L : ℝ) (x : ι → ℝ) := Real.sqrt (L + norm2 x)
def bounded (L : ℝ) (x : ι → ℝ) := fun j => x j / scale L x

omit [DecidableEq ι] in
theorem scale_pos (hL : 0 < L) (x : ι → ℝ) : 0 < scale L x :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hL (norm2_pos x))

omit [DecidableEq ι] in
theorem scale_sq (hL : 0 < L) (x : ι → ℝ) :
    scale L x ^ 2 = L + norm2 x := Real.sq_sqrt (by have := norm2_pos x; positivity)

omit [DecidableEq ι] in
theorem bounded_norm (hL : 0 < L) (x : ι → ℝ) : norm2 (bounded L x) ≤ 1 := by
  have he : norm2 (bounded L x) = norm2 x / scale L x ^ 2 := by
    simp only [norm2,bounded,div_pow,sum_div]
  rw [he,scale_sq hL,div_le_one (add_pos_of_pos_of_nonneg hL (norm2_pos x))]
  exact le_add_of_nonneg_left hL.le

omit [DecidableEq ι] in
theorem scale_diff (hL : 0 < L) (x y : ι → ℝ) :
    (scale L x - scale L y)^2 ≤ norm2 (x - y) := by
  let a := scale L x
  let b := scale L y
  have he : a^2 = L + norm2 x := scale_sq hL x
  have hf : b^2 = L + norm2 y := scale_sq hL y
  have hi : 0 ≤ b^2 * norm2 x + a^2 * norm2 y -
      a*b*(norm2 x + norm2 y - norm2 (x-y)) := by
    simp only [norm2,Pi.sub_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_nonneg fun j _ => by
      convert sq_nonneg (b*x j - a*y j) using 1
      ring
  change (a-b)^2 ≤ _
  have hp : 0 < a*b := mul_pos (scale_pos hL _) (scale_pos hL _)
  apply le_of_mul_le_mul_left _ hp
  rw [show norm2 x = a^2 - L by linarith only [he],
    show norm2 y = b^2 - L by linarith only [hf]] at hi
  linarith only [hi,mul_nonneg hL.le (sq_nonneg (a-b))]

omit [DecidableEq ι] in
theorem bounded_diff (hL : 0 < L) (x y : ι → ℝ) :
    norm2 (bounded L x - bounded L y) ≤
      (4 / (L + norm2 y)) * norm2 (x - y) := by
  let a := scale L x
  let b := scale L y
  have ha : 0 < a := scale_pos hL _
  have hb : 0 < b := scale_pos hL _
  rw [← scale_sq hL y,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hb),mul_comm]
  have hi : b ^ 2 * norm2 (bounded L x - bounded L y) ≤
      2 * norm2 (x - y) + 2 * (a-b)^2 * norm2 (bounded L x) := by
    simp only [norm2,mul_sum,← sum_add_distrib,Pi.sub_apply]
    refine sum_le_sum fun j _ => ?_
    have he : b * (bounded L x j - bounded L y j) =
        (x j - y j) - (a-b)*bounded L x j := by
      change b*(x j/a - y j/b) = (x j-y j) - (a-b)*(x j/a)
      field_simp
      ring
    rw [← mul_pow,he]
    linarith only [sq_nonneg ((x j-y j)+(a-b)*bounded L x j)]
  have hs : (a-b)^2 * norm2 (bounded L x) ≤ norm2 (x-y) :=
    (mul_le_of_le_one_right (sq_nonneg _) (bounded_norm hL x)).trans (scale_diff hL x y)
  exact hi.trans (by linarith only [hs])

theorem normalized_variation (hb : D.Built) (hc : loop (D.run c) e = T) (hL : 0 < L) :
    twins D T e (fun B => norm2 (bounded L (voltageGap D d e (T \ B)) -
        bounded L (voltageGap D d e T))) ≤
    (4 / (L + norm2 (voltageGap D d e T))) *
      (2 * (chance D T e * exposure D e T (rooted D d e T))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (voltage_variation D d hb hc)
    (div_nonneg (by norm_num) (add_nonneg hL.le (norm2_pos _))))
  rw [← twins_mul]
  exact twins_mono D fun _ _ => bounded_diff hL _ _

end Mott.Wind.Probe
