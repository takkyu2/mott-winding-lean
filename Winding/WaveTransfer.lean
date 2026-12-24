module

public import Winding.WaveLimit

/-! # Volume-independent transfer of the two individual-cycle estimates -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
namespace Mott.Wind.Recorder
open Spec
set_option synthInstance.maxSize 512

variable {L K m : ℕ} {δ b w U t β p : ℝ}

def reduction (δ b p : ℝ) := b * δ * p / (4 * Real.pi)

theorem reduction_pos (hδ : 0 < δ) (hb : 0 < b) (hp : 0 < p) :
    0 < reduction δ b p := by unfold reduction; positivity

/-- The winding and probability thresholds change by constants independent of
the side, time, hopping, and refinement. The length threshold is unchanged. -/
theorem probability_transfer_often (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hβ : 0 < β)
    (hK : L^3 ≤ K) (m : ℕ) (h : ℝ) (hw : 0 ≤ w) (hw' : ((m+1:ℕ):ℝ)*w = β*U)
    (i : Axis) (hb : 0 < b) (hδ : 0 < δ) (hp : 0 < p)
    (ha : ∃ᶠ n : ℕ in atTop, p ≤ meshHit L K δ (b * Real.sqrt L) hK n m h
      (div_nonneg ht hu.le) hw i) :
    δ * p / 8 ≤ (timedGibbs L U t β).real (macroEvent L δ (reduction δ b p) i) := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := Real.sqrt_pos.mpr hL
  have hx := detect_time_often hl hu ht hβ hK m h hw hw' i (mul_pos hb hs) hδ.le
    (reduction_pos hδ hb hp).le ha
  have he : Real.pi / (b * Real.sqrt L) * (reduction δ b p * Real.sqrt L) = δ*p/4 := by
    unfold reduction
    field_simp
  rw [he] at hx
  linarith only [hx]

theorem probability_transfer (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hβ : 0 < β)
    (hK : L^3 ≤ K) (m : ℕ) (h : ℝ) (hw : 0 ≤ w) (hw' : ((m+1:ℕ):ℝ)*w = β*U)
    (i : Axis) (hb : 0 < b) (hδ : 0 < δ) (hp : 0 < p)
    (ha : ∀ᶠ n : ℕ in atTop, p ≤ meshHit L K δ (b * Real.sqrt L) hK n m h
      (div_nonneg ht hu.le) hw i) :
    δ * p / 8 ≤ (timedGibbs L U t β).real (macroEvent L δ (reduction δ b p) i) :=
  probability_transfer_often hl hu ht hβ hK m h hw hw' i hb hδ hp ha.frequently

theorem moment_transfer (hl : 3 ≤ L) (hu : 0 < U) (ht : 0 ≤ t) (hβ : 0 < β)
    (hK : L^3 ≤ K) (m : ℕ) (h : ℝ) (hw : 0 ≤ w) (hw' : ((m+1:ℕ):ℝ)*w = β*U)
    (i : Axis) (a : ℝ)
    (ha : ∀ᶠ n : ℕ in atTop, a ≤ meshMean squares (sizeCut (L^3) δ) L K hK n m h
      (div_nonneg ht hu.le) hw i) :
    a ≤ ∫ z, macroSelf δ i z.1 ∂timedGibbs L U t β := by
  rw [macro_integral hl hu ht hβ,← hw']
  exact ge_of_tendsto (mesh_limit _ _ hl hK m h _ hw i) ha

end Mott.Wind.Recorder
