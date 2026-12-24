module

public import Winding.TimedEvent

/-! # Exact cancellation on neutral histories and uniform bounds on both remainders -/

@[expose] public section
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ENNReal
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {U t β : ℝ}

theorem crossing_error {X Y D Q C K x : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hx : 1 ≤ x)
    (hn : 0 ≤ X+Y) (hu : X+Y ≤ C*Real.exp (-x))
    (hd : D = -Q) (hl : 0 ≤ X-Q) (he : X-Q ≤ K*x^4*Real.exp (-x)) :
    |Y-D| ≤ (K+C)*x^4*Real.exp (-x) := by
  have hp : 1 ≤ x^4 := one_le_pow₀ hx
  have h : C*Real.exp (-x) ≤ C*x^4*Real.exp (-x) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hp) (Real.exp_pos _).le
  have h₁ : 0 ≤ K*x^4*Real.exp (-x) := by positivity
  have h₂ : 0 ≤ C*x^4*Real.exp (-x) := by positivity
  rw [hd,abs_le]
  constructor <;> linarith only [hn,hu,h,hl,he,h₁,h₂]

theorem timed_cancellation : Spec.TimedCancellation := by
  obtain ⟨C,s₁,hC,h₁,h⟩ := exact_cancellation
  obtain ⟨_,s₂,_,_,h'⟩ := quantitative
  refine ⟨C,max s₁ s₂,hC,h₁.trans (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  obtain ⟨R,a,d,b,K,L₀,hR,ha,hd,hb,hK,h₀,hv⟩ := h s hs₁
  obtain ⟨R',_,_,_,hR',_,_,_,_,_,ho⟩ := h' s hs₂
  refine ⟨min R R',a,d,b,K,L₀,lt_min hR hR',ha,hd,hb,hK,h₀,
    fun L hL U t β hu ht ht' he hρ => ?_⟩
  have hl : 0 < L := by omega
  have hr := div_pos ht hu
  have hh := mul_pos ht' hu
  have hw := hv L hL (t/U) hr (le_min_iff.mp hρ).1
  unfold InVolume at hw
  rw [← (physical_time hu ht he).1] at hw
  obtain ⟨⟨hp,hg,hg',hj⟩,⟨p,hp',hp₀⟩,hy⟩ := hw
  refine ⟨timed_probability hl hu ht.le ht',ho _ hr (le_min_iff.mp hρ).2 U hu,hp,?_,?_,fun i => ?_⟩
  · refine hg'.trans_eq (timed_event hl hu ht.le ht' (fun p => giant d p.1)
      (fun z => giant d z.2.1) (fun _ _ => Iff.rfl) hg).symm
  · refine (timed_event hl hu ht.le ht' (fun p => ¬pathNeutral p) (fun z => ¬neutral z)
      (fun z h => not_congr (neutral_record hl z h)) (q := p) ?_).trans_le hp₀
    simpa only [ite_not] using hp'
  obtain ⟨p',q,hp₁,hq,hp₂,hq₁,hq₂,hq₃,_⟩ := hy i
  obtain ⟨hi,hlo,hmax,hneg,_,hdiv⟩ := hj i
  have hprob := timed_event hl hu ht.le ht' (pathOpposed i) (opposed i) (opposite_record hl i) hp₁
  have hrest := timed_restricted hl hu ht.le ht' (pathOpposed i) (opposed i)
    (pathSelf i) (withinCycle i) (opposite_record hl i) (fun z => record_self z i) hq
  obtain ⟨hX,hY⟩ := timed_observables hl hu ht.le ht' i
  obtain ⟨hx,hy',_⟩ := (path_law L hl U t β hu ht.le ht').2.2.2 i
  obtain ⟨hxp,hsp⟩ := strict_moments hl hr hh i
  have hdv := div_pos hsp hxp
  rw [add_div,div_self hxp.ne',add_comm] at hdv
  dsimp only
  rw [hX,hY,hx,hy',hprob,exact_opposite,hrest]
  exact ⟨hi,hsp,hmax,hneg,hdv,hdiv,preimage_timed _,hp₂,hq₁,rfl,hq₂,hq₃,
    crossing_error hC hK (by exact_mod_cast (show 1 ≤ L by omega)) hlo hmax rfl hq₂ hq₃⟩

end Mott.Wind.Time
