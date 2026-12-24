module

public import Winding.PathMeasure
public import Winding.FullSupport

/-! # Uniform winding and coexistence for physical real-hop paths -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {r B β U t : ℝ} {x y : Named L} {v w : List (Hop L)}

open Filter
variable {s : ℝ}

theorem physical_time (hu : 0 < U) (ht : 0 < t) (hs : 2*β*t^2/U = s) :
    β*U = beta s (t/U) ∧ β = inverseTemperature U s (t/U) := by
  rw [← hs]
  unfold beta inverseTemperature
  constructor <;> field_simp

theorem ordered_wq : Spec.OrderedWQ := by
  obtain ⟨C,s₀,hC,h₀,h⟩ := quantitative
  refine ⟨C,s₀,hC,h₀,fun s hs => ?_⟩
  obtain ⟨R,a,d,L₀,hR,ha,hd,hL₀,hv,hq,ho⟩ := h s hs
  refine ⟨R,a,d,L₀,hR,ha,hd,hL₀,?_,?_,?_⟩
  · intro L hL U t β hu ht hb he hρ
    have hl : 0 < L := by omega
    have hℓ : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
    have hr := div_pos ht hu
    have hB := mul_pos hb hu
    have hp := hv L hL (t/U) hr hρ
    unfold InVolume at hp
    rw [← (physical_time hu ht he).1] at hp
    obtain ⟨_,hg,hg',hx⟩ := hp
    obtain ⟨hμ,_,_,hi⟩ := path_law L hl U t β hu ht.le hb
    refine ⟨hμ,?_,fun i => ?_⟩
    · rw [path_event L U t β (fun p => giant d p.1)]
      exact hg'.trans_eq (gibbs_event (P := fun z => giant d z.2.1) hr.le hB.le hg).symm
    obtain ⟨hX,hY,_,_,_,_,_,_,hw⟩ := hi i
    obtain ⟨h₁,h₂,h₃,h₄,_,h₅⟩ := hx i
    obtain ⟨hx',ht'⟩ := strict_moments hl hr hB i
    dsimp only
    rw [hX,hY] at hw ⊢
    refine ⟨(le_div_iff₀ hℓ).mpr h₁,?_,ht',h₃,?_,h₄,?_,h₅⟩
    · rw [hw,div_eq_iff hℓ.ne']
      ring
    · have hn : 1 ≤ (L:ℝ) := by exact_mod_cast hl
      exact (div_le_self h₂ hn).trans (h₃.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC.le (by linarith)) (Real.exp_pos _).le))
    · have ht'' := div_pos ht' hx'
      rwa [add_div,div_self hx'.ne',add_comm] at ht''
  · intro ε hε
    filter_upwards [hq ε hε,eventually_gt_atTop 0] with L hh hl
    intro U t β hu ht hb he hρ i
    obtain ⟨hx,hy,_⟩ := (path_law L hl U t β hu ht.le hb).2.2.2 i
    rw [hx,hy,(physical_time hu ht he).1]
    exact hh _ (div_pos ht hu) hρ i
  intro U t β hu ht _ he hρ
  exact ⟨(physical_time hu ht he).2,ho _ (div_pos ht hu) hρ U hu⟩

end Mott.Wind.Time
