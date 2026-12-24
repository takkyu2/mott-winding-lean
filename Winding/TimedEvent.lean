module

public import Winding.TimedEventStatement
public import Winding.TimedLaw

/-! # Transporting events and restricted integrals through both history projections -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

variable {r B q : ℝ}

theorem neutral_record (hl : 0 < L) (z : Sample L) (hz : density r B z ≠ 0) :
    pathNeutral (record z) ↔ neutral z := by
  have h (i : Axis) : totalTurns i (record z) = (winding z.2.2.2 i : ℝ) := by
    unfold totalTurns
    simp only [record_turn]
    rw [← turn_sum z.2.1,Int.cast_sum]
    exact sum_congr rfl (fun A ha => quotient_turns hl i z hz A ha)
  simp only [pathNeutral,neutral,h,Int.cast_eq_zero]

theorem opposite_record (hl : 0 < L) (i : Axis) (z : Sample L) (hz : density r B z ≠ 0) :
    pathOpposed i (record z) ↔ opposed i z := by
  simp only [pathOpposed,opposed,neutral_record hl z hz,record_turn]
  rfl

theorem preimage_timed (P : Spec.Path L → Prop) : MeasurableSet {z : Timed L | P z.1} :=
  (forget_measurable L) (show MeasurableSet {p | P p} from trivial)

theorem timed_restricted (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (P : Spec.Path L → Prop) (Q : Sample L → Prop) [DecidablePred Q]
    (f : Spec.Path L → ℝ) (g : Sample L → ℝ)
    (he : ∀ z, density (t/U) (β*U) z ≠ 0 → (P (record z) ↔ Q z))
    (hf : ∀ z, f (record z) = g z)
    (hs : HasSum (fun z => if Q z then density (t/U) (β*U) z * g z else 0) q) :
    (∫ z in {z : Timed L | P z.1}, f z.1 ∂timedGibbs L U t β) = q := by
  let F := Set.indicator {p | P p} f
  have hg : HasSum (fun z => density (t/U) (β*U) z * F (record z)) q := by
    refine hs.congr_fun (fun z => ?_)
    by_cases hz : density (t/U) (β*U) z = 0
    · simp [hz]
    simp [F,Set.indicator,he z hz,hf,mul_ite]
  obtain ⟨hi,hq⟩ := gibbs_real (g := fun z => F (record z)) (div_nonneg ht hu.le)
    (mul_nonneg hb.le hu.le) hg
  have h := (transfer_record hl hu ht hb F _ (fun _ => rfl) hi).2
  rw [← integral_indicator (preimage_timed P)]
  exact h.trans hq

theorem timed_event (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (P : Spec.Path L → Prop) (Q : Sample L → Prop) [DecidablePred Q]
    (he : ∀ z, density (t/U) (β*U) z ≠ 0 → (P (record z) ↔ Q z))
    (hs : HasSum (fun z => if Q z then density (t/U) (β*U) z else 0) q) :
    (timedGibbs L U t β).real {z | P z.1} = q := by
  rw [← setIntegral_one_eq_measureReal]
  refine timed_restricted hl hu ht hb P Q (fun _ => 1) (fun _ => 1) he (fun _ => rfl) ?_
  simpa only [mul_one] using hs

theorem exact_opposite (i : Axis) (μ : Measure (Timed L)) :
    (∫ z in {z | pathOpposed i z.1}, pathCross i z.1 ∂μ) =
      -(∫ z in {z | pathOpposed i z.1}, pathSelf i z.1 ∂μ) := by
  rw [← integral_neg]
  refine setIntegral_congr_fun (preimage_timed _) fun z hz => ?_
  have h : pathSelf i z.1 + pathCross i z.1 = totalTurns i z.1 ^ 2 :=
    quad_split (cycles z.1.1) (pathTurns i z.1)
  rw [hz.1 i,zero_pow (by decide : 2 ≠ 0)] at h
  linarith only [h]

end Mott.Wind.Time
