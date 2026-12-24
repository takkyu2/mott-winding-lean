module

public import Winding.Gibbs
public import Winding.Identification
public import Winding.ExactCancellation

/-! # All observables and bounds under a single canonical probability measure -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C K b q : ℝ}
open MeasureTheory

theorem gibbs_marginal (hr : 0 ≤ r) (hb : 0 ≤ B) (σ : Wiring (L^3)) :
    (gibbs L r B).real {z | z.2.1 = σ} = prob L r B σ := by
  apply gibbs_event (P := fun z => z.2.1 = σ) hr hb
  simpa only [average,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using
    seam_expectation hr hb (fun τ => if τ = σ then 1 else 0)

theorem integral_law : Spec.IntegralLaw := by
  intro L hl U t β hu ht hb i
  let r := t/U
  let B := β*U
  have hr : 0 ≤ r := div_nonneg ht hu.le
  have hB : 0 ≤ B := (mul_pos hb hu).le
  obtain ⟨_,_,_,_,he,hp,h₁,h₂,h₃⟩ := physical_finite L hl U t β hu ht hb i
  obtain ⟨hi,hI⟩ := gibbs_real (g := withinCycle i) hr hB h₁
  obtain ⟨hj,hJ⟩ := gibbs_real (g := betweenCycles i) hr hB h₂
  obtain ⟨hw,hW⟩ := gibbs_real (g := fun z => (winding z.2.2.2 i : ℝ)^2) hr hB h₃
  refine ⟨gibbs_probability _ hr hB,gibbs_singleton hr hB,gibbs_marginal hr hB,fun u => ?_,
    gibbs_integrable (f := absolutePairs i) hr hB hp,hi,hj,hw,hI,hJ,?_,hW,fun φ => ?_⟩
  · exact gibbs_integrable hr hB (he u)
  · exact (joint_sum hr hB i).unique h₃ |>.trans hW.symm
  rw [trace_scale]
  exact gibbs_integral (f := character i φ) hr hB
    (full_character hl hr hB i φ)

theorem integral_uniform : Spec.IntegralUniform := by
  obtain ⟨C,s₁,hC,h₁,h⟩ := exact_cancellation
  obtain ⟨_,s₂,_,_,h'⟩ := quantitative
  refine ⟨C,max s₁ s₂,hC,h₁.trans (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  obtain ⟨R,a,d,b,K,L₀,hR,ha,hd,hb,hK,h₀,hv⟩ := h s hs₁
  obtain ⟨R',_,_,_,hR',_,_,_,_,hu,ho⟩ := h' s hs₂
  refine ⟨min R R',a,d,b,K,L₀,lt_min hR hR',ha,hd,hb,hK,h₀,?_,
    fun r hr hl => ho r hr (le_min_iff.mp hl).2,fun L hl r hr hρ => ?_⟩
  · intro ε he
    filter_upwards [hu ε he] with L hL
    exact fun r hr hρ => hL r hr (le_min_iff.mp hρ).2
  have hl' : 0 < L := by omega
  have hB := (beta_pos (by linarith : 0 < s) hr).le
  obtain ⟨hx,⟨p,hp,hp'⟩,hy⟩ := hv L hl r hr (le_min_iff.mp hρ).1
  obtain ⟨_,hg,hg',hz⟩ := hx
  refine ⟨gibbs_probability L hr.le hB,?_,?_,fun i => ?_⟩
  · exact hg'.trans_eq (gibbs_event (P := fun z => giant d z.2.1) hr.le hB hg).symm
  · exact (gibbs_event (P := fun z => ¬neutral z) hr.le hB
      (q := p) (by simpa only [ite_not] using hp)).trans_le hp'
  obtain ⟨p',q,hp₁,hq,hp₂,hq₁,hq₂,hq₃,_⟩ := hy i
  obtain ⟨hi,ht,ht',_,hj,hj'⟩ := hz i
  have hI := (gibbs_real hr.le hB (within_sum hl' hr.le hB i)).2
  have hJ : (∫ z, betweenCycles i z ∂gibbs L r (beta s r)) = J L r (beta s r) i := by
    refine (gibbs_real hr.le hB ?_).2
    rw [weighted_eq (r := r) (B := beta s r) (f := betweenCycles i)
      (g := fun z => crossTerm i z.2) (fun z hk => quotient_pairs hl' i z hk id)]
    exact (integrable_cross L hr.le hB i).expectation
  have hp₃ := gibbs_event (P := opposed i) hr.le hB hp₁
  have hq₄ := gibbs_set (P := opposed i) (g := withinCycle i) hr.le hB hq
  dsimp only
  rw [hI,hJ,hp₃,hq₄]
  exact ⟨hi,ht,ht',hj,hj',hp₂,hq₁,hq₂,hq₃⟩

end Mott.Wind
