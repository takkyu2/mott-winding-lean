module

public import Winding.WaveDetect
public import Winding.WaveTime

/-! # A lower bound in probability survives the limit at each fixed volume -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology
namespace Mott.Wind.Recorder
open Spec
set_option synthInstance.maxSize 512

variable {L K m N : ℕ} {δ d b w r U t β p : ℝ}

def exactSignal (N L : ℕ) (δ d r B : ℝ) (i : Axis) :=
  (N:ℝ)⁻¹ * ∑ k ∈ range N, exactMean (waves (freq N d k)) (sizeCut (L^3) δ) L r B i

theorem signal_lower_often (hl : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ) (h : ℝ) (hr : 0 ≤ r)
    (hw : 0 ≤ w) (i : Axis) (hn : 0 < N) (hd : 0 < d)
    (ha : ∃ᶠ n : ℕ in atTop, p ≤ meshHit L K δ d hp n m h hr hw i) :
    (1/2)*p ≤ exactSignal N L δ d r (((m+1:ℕ):ℝ)*w) i +
      (N*d)⁻¹^2 * I L r (((m+1:ℕ):ℝ)*w) i := by
  have hs := tendsto_finsetSum (range N) (fun k _ =>
    mesh_limit (waves (freq N d k)) (sizeCut (L^3) δ) hl hp m h hr hw i)
  have hx := (hs.const_mul ((N:ℝ)⁻¹)).add
    ((meshI_limit hl hp m h hr hw i).const_mul ((N*d)⁻¹^2))
  by_contra! hlt
  obtain ⟨n,h',hne⟩ := (ha.and_eventually (hx.eventually (gt_mem_nhds hlt))).exists
  exact not_lt.mpr ((mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (mesh_detect hn hd δ hp n m h hr hw i)) hne

theorem signal_lower (hl : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ) (h : ℝ) (hr : 0 ≤ r)
    (hw : 0 ≤ w) (i : Axis) (hn : 0 < N) (hd : 0 < d)
    (ha : ∀ᶠ n : ℕ in atTop, p ≤ meshHit L K δ d hp n m h hr hw i) :
    (1/2)*p ≤ exactSignal N L δ d r (((m+1:ℕ):ℝ)*w) i +
      (N*d)⁻¹^2 * I L r (((m+1:ℕ):ℝ)*w) i :=
  signal_lower_often hl hp m h hr hw i hn hd ha.frequently

theorem signal_upper (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hβ : 0 < β)
    (i : Axis) (hn : 0 < N) (hd : 0 < d) (hδ : 0 ≤ δ) (hb : 0 ≤ b) :
    δ * exactSignal N L δ d (t/U) (β*U) i ≤
      (Real.pi / d) * (b * Real.sqrt L) + (timedGibbs L U t β).real (macroEvent L δ b i) * 2 := by
  rw [exactSignal,mul_left_comm,inv_mul_le_iff₀ (by positivity : (0:ℝ) < N),mul_sum]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range N) (fun k h =>
      wave_time hl hu ht hβ hn (mem_range.mp h) hd hδ hb i)

theorem detect_time_often (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hβ : 0 < β)
    (hp : L^3 ≤ K) (m : ℕ) (h : ℝ) (hw : 0 ≤ w) (hw' : ((m+1:ℕ):ℝ)*w = β*U)
    (i : Axis) (hd : 0 < d) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (ha : ∃ᶠ n : ℕ in atTop, p ≤ meshHit L K δ d hp n m h (div_nonneg ht hu.le) hw i) :
    δ * ((1/2)*p) ≤ (Real.pi / d) * (b * Real.sqrt L) +
      (timedGibbs L U t β).real (macroEvent L δ b i) * 2 := by
  let a := (Real.pi / d) * (b * Real.sqrt L) +
    (timedGibbs L U t β).real (macroEvent L δ b i) * 2
  have hz : Tendsto (fun N : ℕ => a + δ * ((N*d)⁻¹^2 * I L (t/U) (β*U) i))
      atTop (𝓝 a) := by
    have ht' : Tendsto (fun N : ℕ => (N:ℝ)*d) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hd
    simpa using tendsto_const_nhds (x := a) |>.add
      (((ht'.inv_tendsto_atTop.pow 2).mul_const (I L (t/U) (β*U) i)).const_mul δ)
  refine ge_of_tendsto hz ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hx := signal_lower_often hl hp m h (div_nonneg ht hu.le) hw i hn hd ha
  rw [hw'] at hx
  exact (mul_le_mul_of_nonneg_left hx hδ).trans ((mul_add _ _ _).le.trans
    (add_le_add_left (signal_upper hl hu ht hβ i hn hd hδ hb) _))

theorem detect_time (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hβ : 0 < β)
    (hp : L^3 ≤ K) (m : ℕ) (h : ℝ) (hw : 0 ≤ w) (hw' : ((m+1:ℕ):ℝ)*w = β*U)
    (i : Axis) (hd : 0 < d) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (ha : ∀ᶠ n : ℕ in atTop, p ≤ meshHit L K δ d hp n m h (div_nonneg ht hu.le) hw i) :
    δ * ((1/2)*p) ≤ (Real.pi / d) * (b * Real.sqrt L) +
      (timedGibbs L U t β).real (macroEvent L δ b i) * 2 :=
  detect_time_often hl hu ht hβ hp m h hw hw' i hd hδ hb ha.frequently

end Mott.Wind.Recorder
