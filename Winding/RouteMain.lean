module

public import Winding.RouteRules

/-! # A single macroscopic cycle winds with uniformly positive probability -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.ScaleChoice
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Schedule
set_option exponentiation.threshold 200000
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}
variable {Y Z m m₁ : ℕ}

open Spec Recorder MeasureTheory

def probabilityAt (s : ℝ) : Prop :=
  ∃ R δ b p : ℝ, ∃ L₀ : ℕ,
    0 < R ∧ 0 < δ ∧ 0 < b ∧ 0 < p ∧ 3 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ U t β : ℝ, 0 < U → 0 < t → 0 < β →
      2*β*t^2/U = s → t/U ≤ R →
      let μ := timedGibbs L U t β
      IsProbabilityMeasure μ ∧ ∀ i : Axis,
        MeasurableSet (macroEvent L δ b i) ∧ p ≤ μ.real (macroEvent L δ b i)

set_option maxHeartbeats 1000000 in
theorem Fit.probability (h : Fit b g K t v z H R B y σ)
    (hs : 2048 ≤ s) (hl : (z:ℝ)^100000 ≤ s) (hu : s ≤ (z:ℝ)^100001) :
    probabilityAt s := by
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.size.count_rows hl hu
  obtain ⟨F⟩ := markers h.size.height_pos M (coverCost_pos h.size.layout.base_pos) h.target_pos
  let γ := F.b/F.K
  have hγ : 0 < γ := div_pos F.amount (Nat.cast_pos.mpr F.count)
  obtain ⟨m₀,hm⟩ := (h.all_enough M (Bridge.depth b)).exists
  obtain ⟨m₁,hm₁,he₁⟩ := root_level h.size.radix.base H
  obtain ⟨v₁,b₁,hv⟩ := Route.choose h.size.layout M m₁ hγ
  obtain ⟨d,_,δ,hδ,h₀⟩ := timing_interval hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  have hf : 0 < Grid.fraction H b := Grid.fraction_pos h.size.layout
  let Y := max (↑(b^(4*m₀):ℕ):ℝ) (max (↑(b^(m₁+1):ℕ):ℝ) (2*Route.cost b/γ))
  obtain ⟨l,hl⟩ := eventually_atTop.mp (uniform_volume (h.size.base hr) F le_rfl h.target_lt Y)
  refine ⟨δ,Grid.fraction H b,reduction (Grid.fraction H b) v₁ b₁,
    Grid.fraction H b * b₁ / 8,max 3 (max (3*H) l),hδ,hf,reduction_pos hf hv.1 hv.2.1,
    div_pos (mul_pos hf hv.2.1) (by norm_num),le_max_left _ _,?_⟩
  intro L hL' U τ β hU hτ hβ hs' hδ'
  obtain ⟨hL,hL'⟩ := max_le_iff.mp hL'
  obtain ⟨hH,hL'⟩ := max_le_iff.mp hL'
  refine ⟨Time.timed_probability (by omega) hU hτ.le hβ,fun i =>
    ⟨Time.macro_measurable _ _ _ _,?_⟩⟩
  obtain ⟨inst,u,Z,d',hd,hc,hx,hy,ha⟩ := hl L hL'
  obtain ⟨hy₁,hy₂⟩ := max_le_iff.mp hy
  obtain ⟨hy₂,hy₃⟩ := max_le_iff.mp hy₂
  let : NeZero (3*H) := ⟨by have := h.size.height_pos; omega⟩
  have hit := h.rules hr hd hc hx hy₁ hm
  have hmar := h.margins hr hd hc hm₁ he₁ hy₂
  obtain ⟨w',m,w,hw,T,_⟩ := h₀ (τ/U) (div_pos hτ hU) hδ'
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.size.rate (show 0 < w' by omega)).ne'
  have hh : (M+1)*(N+1) = (M+1)*R*w' := by rw [Nat.mul_assoc,hn]
  have hsh := h.size.sheet hr hn.symm
  have hout := h.size.outlook hr hw
  have hbox := ha T hsh hout hh
  have htime : beta s (τ/U) = β*U := by rw [← hs',beta]; field_simp
  exact Route.physical (ℓ := h.size.layout.resize hd) (N := N) (M := M) (u₀ := u)
    (γ := γ) (ζ := target z) T hL ⟨h.size.height_pos,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize hout hd) hh (hsh.resize hd) hc (hx.resize hd) hit hmar hγ hy₃ (hv.resize hd)
    hbox hU hτ hβ htime i

theorem macro_winding : Spec.MacroWinding := by
  obtain ⟨b,g,σ,h⟩ := radix_exists
  obtain ⟨s₀,hs⟩ := eventually_atTop.mp (at_all_temperatures h)
  refine ⟨max 2048 s₀,lt_of_lt_of_le (by norm_num) (le_max_left _ _),fun s he => ?_⟩
  obtain ⟨hl,_,_,_,_,_,_,_,_,hf,h₁,h₂⟩ := hs s ((le_max_right _ _).trans he)
  exact hf.probability hl h₁ h₂

end Mott.Wind.ScaleChoice
