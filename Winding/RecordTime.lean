module

public import Winding.RecordLimit
public import Winding.MacroTransfer

/-! # Transporting a nonnegative cycle reading to the physical Gibbs law -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
namespace Mott.Wind.Recorder
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {U t β r B : ℝ} (P : Recorder) (g : ℕ → ℝ)

def readPath (i : Axis) (p : Spec.Path L) :=
  ∑ C ∈ cycles p.1, g C.card * P.read (pathTurns i p C) 0 2

theorem observe_sum (hL : 3 ≤ L) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hp : ∀ x, 0 ≤ P.read x 0 2) (hg : ∀ k, 0 ≤ g k) (i : Axis) :
    HasSum (fun z : Sample L => density r B z * observe P g i z.2) (exactMean P g L r B i) := by
  apply Integrable.expectation
  have hf (z : Sample L) : 0 ≤ density r B z * observe P g i z.2 :=
    mul_nonneg (mass_nonneg hr hb _) (sum_nonneg fun _ _ => mul_nonneg (hg _) (hp _))
  apply (summable_sigma_of_nonneg hf).2
  exact ⟨fun _ => (hasSum_fintype _).summable, by
    simpa only [tsum_fintype,density,block] using (sum_read P g hL r B 0 i).summable⟩

theorem timed_read (hL : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (hp : ∀ x, 0 ≤ P.read x 0 2) (hg : ∀ k, 0 ≤ g k) (i : Axis) :
    MeasureTheory.Integrable (fun z : Timed L => readPath P g i z.1) (timedGibbs L U t β) ∧
    (∫ z, readPath P g i z.1 ∂timedGibbs L U t β) = exactMean P g L (t/U) (β*U) i := by
  have hl : 0 < L := by omega
  have hr := div_nonneg ht hu.le
  have hw := mul_nonneg hb.le hu.le
  have hs : HasSum (fun z : Sample L => density (t/U) (β*U) z *
        readPath P g i (record z)) (exactMean P g L (t/U) (β*U) i) := by
    refine (observe_sum P g hL hr hw hp hg i).congr_fun fun z => ?_
    by_cases hz : density (t/U) (β*U) z = 0
    · simp [hz]
    simp only [readPath,Time.record_turn,observe]
    congr 1
    exact sum_congr rfl fun A ha => by rw [quotient_turns hl i z hz A ha]
  obtain ⟨hi,he⟩ := gibbs_real (g := fun z => readPath P g i (record z)) hr hw hs
  obtain ⟨hf,hq⟩ := Time.transfer_record hl hu ht hb (readPath P g i) _ (fun _ => rfl) hi
  exact ⟨hf,hq.trans he⟩

def sizeCut (p : ℕ) (δ : ℝ) (k : ℕ) : ℝ := if δ*p ≤ k then 1 else 0

theorem cut_pos (p : ℕ) (δ : ℝ) (k : ℕ) : 0 ≤ sizeCut p δ k := by
  unfold sizeCut
  split <;> norm_num

theorem macro_integral (hL : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hb : 0 < β)
    (δ : ℝ) (i : Axis) :
    (∫ z, macroSelf δ i z.1 ∂timedGibbs L U t β) =
      exactMean squares (sizeCut (L^3) δ) L (t/U) (β*U) i := by
  have he := (timed_read squares (sizeCut (L^3) δ) hL hu ht hb
    (fun x => sq_nonneg x) (cut_pos _ _) i).2
  simpa only [macroSelf,sum_filter,readPath,squares,sizeCut,Nat.cast_pow,ite_mul,
    one_mul,zero_mul,jet_square] using he

end Mott.Wind.Recorder
