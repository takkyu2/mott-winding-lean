module

public import Winding.RouteMain
public import Winding.MacroPair

/-! # A compensation witness for each large winding on neutral paths -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Time
set_option synthInstance.maxSize 512

open Spec MeasureTheory
variable {L : ℕ} {U t β s δ b a p K : ℝ} {i : Axis} {μ : Measure (Timed L)}
  {z : Timed L} {x : Spec.Path L} {A B : Finset (Particle L)}

theorem compensation (hn : pathNeutral x) (hA : A ∈ cycles x.1)
    (ha : pathTurns i x A ≠ 0) :
    (∑ B ∈ (cycles x.1).erase A, pathTurns i x B) = -pathTurns i x A ∧
    ∃ B ∈ (cycles x.1).erase A, pathTurns i x A * pathTurns i x B < 0 := by
  have h := hn i
  rw [totalTurns,← add_sum_erase _ _ hA] at h
  have he : (∑ B ∈ (cycles x.1).erase A, pathTurns i x B) = -pathTurns i x A :=
    eq_neg_of_add_eq_zero_left ((add_comm ..).trans h)
  refine ⟨he,?_⟩
  by_contra! hc
  have hh := sum_nonneg hc
  rw [← mul_sum,he,mul_neg,← sq] at hh
  exact (neg_lt_zero.mpr (sq_pos_of_ne_zero ha)).not_ge hh

theorem macro_on_neutral (hl : 0 < L) (hb : 0 < b)
    (hh : z ∈ macroEvent L δ b i) (hn : pathNeutral z.1) :
    z ∈ macroOpposed L δ b i := by
  refine ⟨hh,hn,?_⟩
  obtain ⟨A,hA,_,ha⟩ := hh
  have hw := lt_of_lt_of_le (mul_pos hb (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hl))) ha
  obtain ⟨B,hB,hh⟩ := (compensation hn hA (abs_pos.mp hw)).2
  rcases mul_neg_iff.mp hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨A,hA,B,hB,h₁,h₂⟩
  exact ⟨B,(mem_erase.mp hB).2,A,mem_erase.mpr ⟨(mem_erase.mp hB).1.symm,hA⟩,h₂,h₁⟩

theorem macro_joint_measurable (L : ℕ) (δ b : ℝ) (i : Axis) :
    MeasurableSet (macroOpposed L δ b i) :=
  (macro_measurable _ _ _ _).inter (preimage_timed _)

theorem macro_joint_prob [IsFiniteMeasure μ] (hl : 0 < L) (hb : 0 < b)
    (hh : p ≤ μ.real (macroEvent L δ b i)) (he : μ.real {z | ¬pathNeutral z.1} ≤ p/2) :
    p/2 ≤ μ.real (macroOpposed L δ b i) := by
  have hs : macroEvent L δ b i ⊆ macroOpposed L δ b i ∪ {z | ¬pathNeutral z.1} := by
    intro z hz
    by_cases hn : pathNeutral z.1
    · exact Or.inl (macro_on_neutral hl hb hz hn)
    exact Or.inr hn
  have hv := (hh.trans (measureReal_mono hs)).trans (measureReal_union_le _ _)
  linarith only [hv,he]

end Mott.Wind.Time
