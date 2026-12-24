module

import Solution
import Mathlib.Probability.ConditionalProbability

/-! # Downstream physical-unit usage checks

Consumes only `Solution` (and its public specification `PublicSpec`) together
with Mathlib's conditional probability library, verifying that downstream proofs
can apply the continuous-time, macroscopic same-cycle winding, joint threshold,
and conditional prescribed-label theorems directly without importing any
internal proof module.
-/

noncomputable section

open MottWinding Filter MeasureTheory
open scoped Topology

namespace DownstreamCheck
set_option synthInstance.maxSize 512

private theorem timed_curvature (L : ℕ) (hl : 0 < L) (U t β : ℝ) (hu : 0 < U)
    (ht : 0 ≤ t) (hb : 0 < β) (i : Axis) :
    let μ := timedGibbs L U t β
    let F := magneticFree L U t β i
    IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, admissible β z) ∧
    (∫ z, pathSelf i z.1 ∂μ) + (∫ z, pathCross i z.1 ∂μ) =
      (∫ z, totalTurns i z.1 ^ 2 ∂μ) ∧
    (∫ z, totalTurns i z.1 ^ 2 ∂μ) = β * deriv (deriv F) 0 ∧
    (∫ z, totalTurns i z.1 ^ 2 ∂μ) = β * L * helicity L U (t / U) β i := by
  obtain ⟨_, _, _, _, _, hμ, _, _, _, hs, h⟩ := timed_law L hl U t β hu ht hb
  obtain ⟨_, _, _, _, _, hz, _, hd, hc, _⟩ := h i
  refine ⟨hμ, hs, hz, hz.symm.trans ?_, hz.symm.trans hc⟩
  rw [hd.deriv, mul_div_cancel₀ _ hb.ne']

private theorem timed_uniform_cancellation :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧
      ∀ s : ℝ, s₀ ≤ s → ∃ R a : ℝ, ∃ L₀ : ℕ, 0 < R ∧ 0 < a ∧ 3 ≤ L₀ ∧
        ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
          2 * β * t ^ 2 / U = s → t / U ≤ R → ∀ i : Axis,
            let μ := timedGibbs L U t β
            let X := ∫ z, pathSelf i z.1 ∂μ
            let Y := ∫ z, pathCross i z.1 ∂μ
            a ≤ X / L ∧ 0 < X + Y ∧ (X + Y) / L ≤ C * s * Real.exp (-(L : ℝ)) ∧
              0 < Y / X + 1 ∧ Y / X + 1 ≤ C * Real.exp (-(L : ℝ)) / (a * L) := by
  obtain ⟨C, s₀, hC, h₀, h⟩ := timed_wq
  refine ⟨C, s₀, hC, by linarith, fun s hs => ?_⟩
  obtain ⟨R, a, _, L₀, hR, ha, _, hl, hv, _⟩ := h s hs
  refine ⟨R, a, L₀, hR, ha, hl, fun L hL U t β hu ht hb he hρ i => ?_⟩
  obtain ⟨h₁, _, h₂, _, h₃, _, h₄, h₅⟩ := (hv L hL U t β hu ht hb he hρ).2.2 i
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

private theorem joint_shared_thresholds :
    ∃ C s₀ : ℝ, 0 < C ∧ 2048 ≤ s₀ ∧
      ∀ s : ℝ, s₀ ≤ s → ∃ R δ b p : ℝ, ∃ L₀ : ℕ,
        0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 3 ≤ L₀ ∧
        ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
          2 * β * t ^ 2 / U = s → t / U ≤ R → ∀ i : Axis,
            let μ := timedGibbs L U t β
            let E := macroOpposed L δ b i
            p ≤ μ.real E ∧
            p * b ^ 2 * L ≤ (∫ z in E, macroSelf δ i z.1 ∂μ) ∧
            (∫ z in E, macroCross δ i z.1 ∂μ) = -(∫ z in E, macroSelf δ i z.1 ∂μ) ∧
            0 < timedI L U t β i + timedJ L U t β i ∧
            timedI L U t β i + timedJ L U t β i ≤ C * Real.exp (-(L : ℝ)) := by
  obtain ⟨C, s₀, hC, h₀, h⟩ := joint_winding
  refine ⟨C, s₀, hC, h₀, fun s hs => ?_⟩
  obtain ⟨R, δ, b, p, L₀, hR, hδ, hb, hp, hl, hv⟩ := h s hs
  refine ⟨R, δ, b, p, L₀, hR, hδ, hb, hp, hl, fun L hL U t β hu ht hβ he hρ i => ?_⟩
  obtain ⟨_, _, _, _, _, hi⟩ := hv L hL U t β hu ht hβ he hρ
  obtain ⟨_, hE, _, _, haQ, _, _, _, hneg, _, _, _, _, _, _, _, _, hpos, hcap, _⟩ := hi i
  exact ⟨hE, haQ, hneg, hpos, hcap⟩

/-- Event that all prescribed particle labels in `P` belong to one cycle of size at least `δ L³`. -/
private def together {L : ℕ} (δ : ℝ) (P : Finset (Particle L)) : Set (Timed L) :=
  {z | ∃ A ∈ cycles z.1.1, P ⊆ A ∧ δ * (L : ℝ) ^ 3 ≤ A.card}

private theorem cond_event_formula {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {G F : Set Ω} (hG : MeasurableSet G) (h : F ⊆ G) :
    (ProbabilityTheory.cond μ G).real F = μ.real F / μ.real G := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hG, Set.inter_eq_self_of_subset_right h,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

private theorem preimage_timed_measurable {L : ℕ} (P : Path L → Prop) :
    MeasurableSet {z : Timed L | P z.1} := by
  have hf : Measurable (Sigma.fst : Timed L → Path L) :=
    fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun p =>
      (measurable_const : Measurable fun _ : Times p => p) hs
  exact hf (show MeasurableSet {p : Path L | P p} from trivial)

/-- Conditioning purely on `k` prescribed labels lying in a common macroscopic cycle
yields equal uniformly positive conditional probabilities for both winding signs
together with exact all-axis neutrality. -/
private theorem conditioned_macro_winding :
    ∃ s₀ : ℝ, 2048 ≤ s₀ ∧
      ∀ s : ℝ, s₀ ≤ s → ∃ R δ b : ℝ, 0 < R ∧ 0 < δ ∧ 0 < b ∧
        ∀ k : ℕ, 0 < k → ∃ p : ℝ, ∃ L₀ : ℕ, 0 < p ∧ 3 ≤ L₀ ∧
          ∀ L : ℕ, L₀ ≤ L → (∃ P : Finset (Particle L), P.card = k) ∧
            ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β → 2 * β * t ^ 2 / U = s → t / U ≤ R →
              ∀ (i : Axis) (P : Finset (Particle L)), P.card = k →
                let μ := timedGibbs L U t β
                let G := together δ P
                let ν := ProbabilityTheory.cond μ G
                let F := taggedEvent δ b i P
                IsProbabilityMeasure μ ∧ MeasurableSet G ∧ 2 * p ≤ μ.real G ∧
                IsProbabilityMeasure ν ∧ MeasurableSet (F 1) ∧ MeasurableSet (F (-1)) ∧
                Disjoint (F 1) (F (-1)) ∧
                p ≤ ν.real (F 1) ∧ ν.real (F 1) = ν.real (F (-1)) ∧
                2 * p ≤ ν.real (F 1 ∪ F (-1)) := by
  obtain ⟨s₀, h₀, hs₀⟩ := fixed_tags
  refine ⟨s₀, h₀, fun s hs => ?_⟩
  obtain ⟨R, δ, b, hR, hδ, hb, hv⟩ := hs₀ s hs
  refine ⟨R, δ, b, hR, hδ, hb, fun k hk => ?_⟩
  obtain ⟨p, N, hp, hN, hn⟩ := hv k hk
  refine ⟨p, N, hp, hN, fun L hL => ?_⟩
  obtain ⟨hex, h⟩ := hn L hL
  refine ⟨hex, fun U t β hu ht hβ he hr i P hP => ?_⟩
  obtain ⟨hμ, _, hz⟩ := h U t β hu ht hβ he hr
  obtain ⟨hd, hf, _, heq, hboth⟩ := hz i P hP
  let μ := timedGibbs L U t β
  let G := together δ P
  let F := taggedEvent δ b i P
  let : IsProbabilityMeasure μ := hμ
  have hm : MeasurableSet G :=
    preimage_timed_measurable (fun q : Path L => ∃ A ∈ cycles q.1, P ⊆ A ∧ δ * (L : ℝ) ^ 3 ≤ A.card)
  have hm1 : MeasurableSet (F 1) := preimage_timed_measurable (tagged δ b i P 1)
  have hm2 : MeasurableSet (F (-1)) := preimage_timed_measurable (tagged δ b i P (-1))
  have hs' (u : ℝ) : F u ⊆ G := by
    rintro z ⟨_, A, hA, ha, hl, _⟩
    exact ⟨A, hA, ha, hl⟩
  have hs₂ : F 1 ∪ F (-1) ⊆ G := Set.union_subset (hs' 1) (hs' (-1))
  have htwo : 2 * p ≤ μ.real (F 1 ∪ F (-1)) :=
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 2)).trans_eq hboth.symm
  have hlow : 2 * p ≤ μ.real G := htwo.trans (measureReal_mono hs₂)
  have hpos : 0 < μ.real G := (mul_pos (by norm_num) hp).trans_le hlow
  have hne : μ G ≠ 0 := by
    intro hzero
    rw [measureReal_def, hzero, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  have hle : μ.real G ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  have gain {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) : a ≤ x / μ.real G :=
    (le_div_iff₀ hpos).mpr ((mul_le_of_le_one_right ha hle).trans hx)
  refine ⟨hμ, hm, hlow, ProbabilityTheory.cond_isProbabilityMeasure hne, hm1, hm2, hd, ?_, ?_, ?_⟩
  · rw [cond_event_formula μ hm (hs' 1)]
    exact gain hp.le hf
  · rw [cond_event_formula μ hm (hs' 1), cond_event_formula μ hm (hs' (-1))]
    exact congrArg (· / μ.real G) heq
  · rw [cond_event_formula μ hm hs₂]
    exact gain (by positivity) htwo

end DownstreamCheck

#print axioms DownstreamCheck.timed_curvature
#print axioms DownstreamCheck.timed_uniform_cancellation
#print axioms DownstreamCheck.joint_shared_thresholds
#print axioms DownstreamCheck.conditioned_macro_winding
