module

public import Winding.PathMesh
public import Winding.Uniform

/-! # Positive linear contribution from the macroscopic cycles themselves, uniformly in hopping -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

open Filter Schedule Plots
set_option exponentiation.threshold 200000

namespace ScaleChoice
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}

set_option maxHeartbeats 800000 in
theorem Fit.macroscopic (h : Fit b g K t v z H R B y σ)
    (hs : 2048 ≤ s) (hl : (z:ℝ)^100000 ≤ s) (hu : s ≤ (z:ℝ)^100001) :
    macroAt s := by
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.size.count_rows hl hu
  obtain ⟨F⟩ := markers h.size.height_pos M (coverCost_pos h.size.layout.base_pos) h.target_pos
  let γ := F.b/F.K
  have hγ : 0 < γ := div_pos F.amount (Nat.cast_pos.mpr F.count)
  obtain ⟨m₀,hm⟩ := (h.all_enough M (chartCount b)).exists
  obtain ⟨d,_,δ,hδ,h₀⟩ := timing_interval hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  let ξ := densityGain h.size.layout γ (target z) / 4
  have hξ : 0 < ξ := div_pos (densityGain_pos _ hγ h.target_lt) (by norm_num)
  refine ⟨δ,ξ/3,macroGain h.size.layout ξ (γ/2) (Plots.budget b),hδ,by positivity,
    macroGain_pos _ hξ (half_pos hγ) (Plots.budget_nonneg _),?_⟩
  let Y := max (↑(b^(4*m₀):ℕ):ℝ) (2*surveyCost b/(γ/2))
  filter_upwards [uniform_volume (h.size.base hr) F le_rfl h.target_lt Y,
    eventually_ge_atTop 3,eventually_ge_atTop (3*H)] with L hbox hL hH
  obtain ⟨inst,u,Z,d',hd,hc,hx,hy,ha⟩ := hbox
  obtain ⟨hy₁,hy₂⟩ := max_le_iff.mp hy
  let : NeZero (3*H) := ⟨by have := h.size.height_pos; omega⟩
  have hit := h.assemble hr hd hc hx hy₁ hm
  intro r hp he
  obtain ⟨w',m,w,hw,T,_⟩ := h₀ r hp he
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.size.rate (show 0 < w' by omega)).ne'
  have hh : (M+1)*(N+1) = (M+1)*R*w' := by rw [Nat.mul_assoc,hn]
  have hsh := h.size.sheet hr hn.symm
  have hout := h.size.outlook hr hw
  have hbox := ha T hsh hout hh
  have hq := hc.quality (hx.resize hd)
  have hm' := hbox.mark (zone_of_size rfl hc.short) hq.strata.fits hc.mass hγ h.target_lt
  exact macro_from_box (ξ := ξ) (ℓ := h.size.layout.resize hd) (N := N) (M := M) (u₀ := u)
    (γ := γ/2) (ζ := target z) T hL ⟨h.size.height_pos,hH⟩ (zone_of_size rfl hc.short) rfl
    (outlook_resize hout hd) hh (hsh.resize hd) hc (hx.resize hd) hit hm'
    hξ (half_pos hγ) hy₂

theorem macro_lower : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → macroAt s := by
  obtain ⟨b,g,σ,h⟩ := radix_exists
  obtain ⟨s₀,hs⟩ := eventually_atTop.mp (at_all_temperatures h)
  refine ⟨max 2048 s₀,lt_of_lt_of_le (by norm_num) (le_max_left _ _),fun s he => ?_⟩
  obtain ⟨hl,_,_,_,_,_,_,_,_,hf,h₁,h₂⟩ := hs s ((le_max_right _ _).trans he)
  exact hf.macroscopic hl h₁ h₂

end ScaleChoice

theorem macroscopic_moment : Spec.MacroMoment := physical_macro ScaleChoice.macro_lower

end Mott.Wind
