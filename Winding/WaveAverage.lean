module

public import Winding.RecordWaves

/-! # A finite set of real frequencies detects any large winding up to a quadratic tail -/

@[expose] public section
noncomputable section
open Classical Finset Real
namespace Mott.Wind.Recorder

variable {d x : ℝ} {N : ℕ}

def waveStep (N : ℕ) (d : ℝ) := (π / 2) / (N*d)
def freq (N : ℕ) (d : ℝ) (k : ℕ) := (2*k+1:ℝ) * waveStep N d
def blend (N : ℕ) (d x : ℝ) := (N:ℝ)⁻¹ * ∑ k ∈ range N, (waves (freq N d k)).read x 0 2

theorem blend_pos (N : ℕ) (d x : ℝ) : 0 ≤ blend N d x :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => waves_pos _ _)

theorem blend_bound (hn : 0 < N) (d x : ℝ) : blend N d x ≤ 2 := by
  rw [blend,inv_mul_le_iff₀ (by positivity : (0:ℝ) < N)]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range N) (fun k _ => waves_le (freq N d k) x)

theorem wave_small (hn : 0 < N) (hd : 0 < d) {k : ℕ} (hk : k < N) :
    |freq N d k| ≤ π / d := by
  unfold freq waveStep
  have hp : (2*k+1:ℝ) ≤ 2*N := by exact_mod_cast (by omega : 2*k+1 ≤ 2*N)
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (π / 2) / (N*d))).trans_eq ?_
  field_simp

theorem blend_small (hn : 0 < N) (hd : 0 < d) (x : ℝ) :
    blend N d x ≤ (π / d)*|x| := by
  rw [blend,inv_mul_le_iff₀ (by positivity : (0:ℝ) < N)]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range N) (fun k h => (waves_small (freq N d k) x).trans
      (mul_le_mul_of_nonneg_right (wave_small hn hd (mem_range.mp h)) (abs_nonneg x)))

theorem half_wave (x : ℝ) (n : ℕ) :
    2 * sin x * (∑ k ∈ range n, cos ((2*k+1:ℝ)*x)) = sin (2*n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    rw [show 2*n*x = (2*n+1)*x-x by ring,
      show 2*(n+1:ℝ)*x = (2*n+1)*x+x by ring,sin_add,sin_sub]
    ring

theorem blend_large (hn : 0 < N) (hd : 0 < d) (hx : d ≤ |x|) (hx' : |x| ≤ N*d) :
    1/2 ≤ blend N d x := by
  let y := waveStep N d * x
  let S := ∑ k ∈ range N, cos ((2*k+1:ℝ)*y)
  have hn' : (0:ℝ) < N := by positivity
  have ht : |y| = π/2*(|x|/(N*d)) := by
    dsimp only [y,waveStep]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ π/2/(N*d))]
    ring
  have ha : |y| ≤ π/2 := by
    rw [ht]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hx')
  have hb : 1/(N:ℝ) ≤ |sin y| := by
    apply le_trans _ (mul_abs_le_abs_sin ha)
    rw [ht,show 2 / π * (π / 2 * (|x| / (N*d))) = |x| / (N*d) by field_simp]
    rw [div_le_div_iff₀ hn' (by positivity),one_mul,mul_comm |x|]
    exact mul_le_mul_of_nonneg_left hx hn'.le
  have hc : 2 * (1/(N:ℝ)) * |S| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_two)
      (abs_nonneg S)).trans ?_
    rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul,← abs_mul]
    rw [show 2*sin y*S = _ from half_wave y N]
    exact abs_sin_le_one _
  rw [blend,le_inv_mul_iff₀ hn']
  simp only [waves_read,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    freq,mul_assoc]
  change (N:ℝ)*(1/2) ≤ N - S
  have hv : 2 * |S| ≤ N := by
    rw [show 2*(1/(N:ℝ))*|S| = 2*|S|/N by ring,div_le_one hn'] at hc
    exact hc
  linarith only [hv,le_abs_self S]

theorem detect (hn : 0 < N) (hd : 0 < d) (hx : d ≤ |x|) :
    1/2 ≤ blend N d x + (N*d)⁻¹^2 * x^2 := by
  by_cases h : |x| ≤ N*d
  · exact (blend_large hn hd hx h).trans (le_add_of_nonneg_right (by positivity))
  have hv : 1 ≤ (N*d)⁻¹ * |x| := by
    rw [le_inv_mul_iff₀ (by positivity : (0:ℝ) < N*d),mul_one]
    exact (not_le.mp h).le
  have hh := pow_le_pow_left₀ zero_le_one hv 2
  rw [mul_pow,sq_abs] at hh
  linarith only [hh,blend_pos N d x]

end Mott.Wind.Recorder
