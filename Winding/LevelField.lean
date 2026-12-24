module

public import Winding.LevelBonus

/-! # An exact difference identity for resolvent probes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}
open Probe
variable {ι : Type} [Fintype ι]


def field (d : ℝ) (x : ι → ℝ) := fun i => amp d (norm2 x) * x i

theorem field_norm (d : ℝ) (x : ι → ℝ) : norm2 (field d x) = amp d (norm2 x)^2 * norm2 x := by
  simp only [norm2,field,mul_pow,mul_sum]

theorem fields_budget (hL : 0 < L) (n : ℕ) (x : ι → ℝ) :
    ∑ k ∈ range n, norm2 (field (level L k) x) ≤ 2 := by
  simp only [field_norm]
  exact weight_sum hL (norm2_pos _) n

theorem field_bilinear (d : ℝ) (x y : ι → ℝ) :
    norm2 (field d x - field d y) =
      amp d (norm2 x) * amp d (norm2 y) * norm2 (x-y) +
      (amp d (norm2 x) - amp d (norm2 y)) *
      (amp d (norm2 x) * norm2 x - amp d (norm2 y) * norm2 y) := by
  let p := amp d (norm2 x)
  let q := amp d (norm2 y)
  change ∑ j, (p*x j - q*y j)^2 = p*q*norm2 (x-y) + (p-q)*(p*norm2 x-q*norm2 y)
  simp only [norm2,mul_sum,← sum_sub_distrib,← sum_add_distrib,Pi.sub_apply]
  exact sum_congr rfl fun j _ => by ring

theorem amp_balance (hd : 0 < d) (hH : 0 ≤ H) :
    amp d H * H = Real.sqrt d - d * amp d H := by
  unfold amp
  field_simp
  ring

theorem field_balance (hd : 0 < d) (x y : ι → ℝ) :
    norm2 (field d x - field d y) + (bias d (norm2 x) - bias d (norm2 y))^2 =
      amp d (norm2 x) * amp d (norm2 y) * norm2 (x-y) := by
  have he (H : ℝ) : bias d H = Real.sqrt d * amp d H := by
    rw [amp,← mul_div_assoc,← sq,Real.sq_sqrt hd.le,bias]
  rw [field_bilinear,amp_balance hd (norm2_pos _),amp_balance hd (norm2_pos _),
    he,he,← mul_sub,mul_pow,Real.sq_sqrt hd.le]
  ring

end Mott.Wind.Level
