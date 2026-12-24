module

public import Winding.TimedCancellation

/-! # Transferring the size-selected self term and controlling the mass of an arbitrary path event -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

variable {s r B d ξ : ℝ}

theorem giant_subset (hd : d ≤ ξ) (L : ℕ) :
    {z : Timed L | giant ξ z.1.1} ⊆ {z : Timed L | giant d z.1.1} := by
  rintro z ⟨A,hA,ha⟩
  exact ⟨A,hA,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) ha⟩

theorem selected_sum (hl : 0 < L) (hr : 0 ≤ r) (hb : 0 ≤ B) (d : ℝ) (i : Axis) :
    HasSum (fun z : Sample L => if giant d z.2.1 then density r B z * withinCycle i z else 0)
      (classI L (giantFlag d) r B i) := by
  refine (class_integrable L hr hb i d).expectation.congr_fun fun z => ?_
  by_cases hz : density r B z = 0
  · simp [hz]
  have he : withinCycle i z = selfTerm i z.2 :=
    sum_congr rfl (fun A ha => congrArg (· ^ 2) (quotient_turns hl i z hz A ha))
  simp [giantFlag,flag,he,ite_mul,mul_ite]

theorem selected_integral (hl : 0 < L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (d : ℝ) (i : Axis) :
    (∫ z in {z : Timed L | giant d z.1.1}, pathSelf i z.1 ∂timedGibbs L U t β) =
      classI L (giantFlag d) (t/U) (β*U) i :=
  timed_restricted hl hu ht hb (fun p => giant d p.1) (fun z => giant d z.2.1)
    (pathSelf i) (withinCycle i) (fun _ _ => Iff.rfl) (fun z => record_self z i)
    (selected_sum hl (div_nonneg ht hu.le) (mul_nonneg hb.le hu.le) d i)

theorem selected_lower (hl : 0 < L) (hu : 0 < U) (ht : 0 < t) (hb : 0 < β)
    (hs : 2*β*t^2/U = s) (hd : d ≤ ξ) (i : Axis) :
    classI L (giantFlag ξ) (t/U) (beta s (t/U)) i ≤
      ∫ z in {z : Timed L | giant d z.1.1}, pathSelf i z.1 ∂timedGibbs L U t β := by
  rw [← (physical_time hu ht hs).1,← selected_integral hl hu ht.le hb]
  obtain ⟨_,_,hi,_⟩ := (path_law L hl U t β hu ht.le hb).2.2.2 i
  have hf := (transfer hl hu ht.le hb _ hi).1
  refine setIntegral_mono_set hf.integrableOn ?_ (ae_of_all _ (giant_subset hd L))
  exact ae_of_all _ fun _ => sum_nonneg fun _ _ => sq_nonneg _

/-- An arbitrary restriction on the actual permutation and physical hop list
can be charged to its probability without any independence assumption. -/
theorem timed_bound (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 < t) (hb : 0 < β)
    (h : 2*β*t^2/U = s) (hs : 0 < s) (hr : 512*(t/U) ≤ 1)
    (P : Spec.Path L → Prop) (i : Axis) :
    (∫ z in {z : Timed L | P z.1}, pathSelf i z.1 ∂timedGibbs L U t β) ≤
      baseCost s * (L:ℝ)^4 * (timedGibbs L U t β).real {z | P z.1} +
        4*Real.exp (-(L:ℝ)) := by
  have hl' : 0 < L := by omega
  let Q (z : Sample L) := P (record z)
  obtain ⟨p,q,hp,hq⟩ := event_sums hl' (div_pos ht hu).le (mul_pos hb hu).le Q i
  rw [timed_event hl' hu ht.le hb P Q (fun _ _ => Iff.rfl) hp,
    timed_restricted hl' hu ht.le hb P Q (pathSelf i) (withinCycle i)
      (fun _ _ => Iff.rfl) (fun z => record_self z i) hq]
  rw [(physical_time hu ht h).1] at hp hq
  exact event_bound (P := Q) hl (div_pos ht hu) hs hr i hp hq

end Mott.Wind.Time
