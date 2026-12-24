module

public import Winding.WaveAverage
public import Winding.RecordTime

/-! # The bounded recorder can charge only cycles meeting both cutoffs -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
namespace Mott.Wind.Recorder
open Spec
set_option synthInstance.maxSize 512

variable {L N k : ℕ} {U t β δ b d : ℝ}

theorem charge_count {p : ℕ} (hp : 0 < p) (σ : Wiring p) (hδ : 0 ≤ δ)
    (F : Finset (Fin p) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ C ∈ cycles σ, δ*p ≤ C.card → F C ≤ K) :
    δ * (∑ C ∈ cycles σ, sizeCut p δ C.card * F C) ≤ K := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℝ) < p)
  have he : ∑ C ∈ cycles σ, (C.card:ℝ) = p := by
    simpa using sum_cycles σ (fun _ => (1:ℝ))
  rw [← mul_assoc,mul_comm (p:ℝ) δ,mul_sum]
  conv_rhs => lhs; rw [← he]
  rw [sum_mul]
  refine sum_le_sum fun C ha => ?_
  unfold sizeCut
  split
  next h =>
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left (hc C ha h) (by positivity)).trans
      (mul_le_mul_of_nonneg_right h hK)
  simp only [zero_mul,mul_zero]
  positivity

theorem wave_at (hl : 0 < L) (hn : 0 < N) (hk : k < N)
    (hd : 0 < d) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (i : Axis) (z : Timed L) :
    δ * readPath (waves (freq N d k)) (sizeCut (L^3) δ) i z.1 ≤
      (Real.pi / d) * (b * Real.sqrt L) +
      (macroEvent L δ b i).indicator (fun _ => (2:ℝ)) z := by
  by_cases h : z ∈ macroEvent L δ b i
  · rw [Set.indicator_of_mem h]
    exact (charge_count (by positivity : 0 < L^3) z.1.1 hδ _
      zero_le_two (fun _ _ _ => waves_le _ _)).trans (le_add_of_nonneg_left (by positivity))
  rw [Set.indicator_of_notMem h,add_zero]
  unfold readPath
  apply charge_count (by positivity) _ hδ _ (by positivity)
  intro C hc hs
  have hu : |pathTurns i z.1 C| < b * Real.sqrt L := by
    refine lt_of_not_ge fun h' => h ⟨C,hc,?_,h'⟩
    simpa only [Nat.cast_pow] using hs
  exact (waves_small _ _).trans
    (mul_le_mul (wave_small hn hd hk) hu.le (abs_nonneg _) (by positivity))

theorem wave_time (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hβ : 0 < β)
    (hn : 0 < N) (hk : k < N) (hd : 0 < d) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (i : Axis) :
    δ * exactMean (waves (freq N d k)) (sizeCut (L^3) δ) L (t/U) (β*U) i ≤
      (Real.pi / d) * (b * Real.sqrt L) + (timedGibbs L U t β).real (macroEvent L δ b i) * 2 := by
  have hl' : 0 < L := by omega
  let μ := timedGibbs L U t β
  let : IsProbabilityMeasure μ := Time.timed_probability hl' hu ht hβ
  let A := macroEvent L δ b i
  have hm : MeasurableSet A := Time.macro_measurable _ _ _ _
  obtain ⟨hi,he⟩ := timed_read (waves (freq N d k)) (sizeCut (L^3) δ) hl hu ht hβ
    (waves_pos _) (cut_pos _ _) i
  have hc : MeasureTheory.Integrable (fun _ => (Real.pi / d)*(b * Real.sqrt L)) μ :=
    integrable_const _
  have ha : MeasureTheory.Integrable (A.indicator (fun _ => (2:ℝ))) μ :=
    (integrable_const _).indicator hm
  have h := integral_mono (hi.const_mul δ) (hc.add ha) (wave_at hl' hn hk hd hδ hb i)
  rw [integral_const_mul,he,integral_add' hc ha,integral_const,integral_indicator hm,
    setIntegral_const,smul_eq_mul,smul_eq_mul] at h
  simpa only [probReal_univ,one_mul] using h

end Mott.Wind.Recorder
