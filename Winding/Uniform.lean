module

public import Winding.FixedRatio
public import Winding.BoxMass

/-! # Uniform per-cycle winding in three dimensions and its fixed-parameter corollary -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

open Filter Schedule
set_option exponentiation.threshold 200000

namespace ScaleChoice
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}

def uniformAt (s : ℝ) :=
  ∃ R a γ : ℝ, 0 < R ∧ 0 < a ∧ 0 < γ ∧ ∀ᶠ L : ℕ in atTop,
    ∀ r, 0 < r → r ≤ R →
      γ^2 ≤ P₂ L r (beta s r) + 1 / ((L^3:ℕ):ℝ) ∧
      ∀ i, a ≤ I L r (beta s r) i / L

def markedAt (s : ℝ) :=
  ∃ R a γ : ℝ, 0 < R ∧ 0 < a ∧ 0 < γ ∧ ∀ᶠ L : ℕ in atTop,
    ∀ r, 0 < r → r ≤ R →
      γ^2 ≤ P₂ L r (beta s r) + 1 / ((L^3:ℕ):ℝ) ∧
      ∀ i, a ≤ classI L (giantFlag (γ/4)) r (beta s r) i / L

set_option maxHeartbeats 800000 in
theorem Fit.uniform (h : Fit b g K t v z H R B y σ)
    (hs : 2048 ≤ s) (hl : (z:ℝ)^100000 ≤ s) (hu : s ≤ (z:ℝ)^100001) :
    markedAt s := by
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.size.count_rows hl hu
  obtain ⟨F⟩ := markers h.size.height_pos M (coverCost_pos h.size.layout.base_pos) h.target_pos
  let γ := F.b/F.K
  have hγ : 0 < γ := div_pos F.amount (Nat.cast_pos.mpr F.count)
  obtain ⟨m₀,hm⟩ := (h.all_enough M (chartCount b)).exists
  obtain ⟨d,_,δ,hδ,h₀⟩ := timing_interval hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  refine ⟨δ,gain h.size.layout (γ/2),densityGain h.size.layout γ (target z),
    hδ,gain_pos (half_pos hγ) _,densityGain_pos _ hγ h.target_lt,?_⟩
  let Y := max (↑(b^(4*m₀):ℕ):ℝ) (2*chartCost b/(γ/2))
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
  refine ⟨hbox.pair_bound hL (zone_of_size rfl hc.short) hq.strata.fits hc.mass T.mesh
    hγ h.target_lt,?_⟩
  have hm' := hbox.mark (zone_of_size rfl hc.short) hq.strata.fits hc.mass hγ h.target_lt
  have hξ := densityGain_pos (h.size.layout.resize hd) hγ h.target_lt
  exact giant_from_box (ℓ := h.size.layout.resize hd) (N := N) (M := M) (u₀ := u)
    (γ := γ/2) (ζ := target z) T hL ⟨h.size.height_pos,hH⟩ (zone_of_size rfl hc.short) rfl
    (outlook_resize hout hd) hh (hsh.resize hd) hc (hx.resize hd) hit hm'
    (div_nonneg hξ.le (by norm_num)) (half_pos hγ) hy₂

theorem marked_lower : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → markedAt s := by
  obtain ⟨b,g,σ,h⟩ := radix_exists
  obtain ⟨s₀,hs⟩ := eventually_atTop.mp (at_all_temperatures h)
  refine ⟨max 2048 s₀,lt_of_lt_of_le (by norm_num) (le_max_left _ _),fun s he => ?_⟩
  obtain ⟨hl,_,_,_,_,_,_,_,_,hf,h₁,h₂⟩ := hs s ((le_max_right _ _).trans he)
  exact hf.uniform hl h₁ h₂

theorem uniform_lower : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → uniformAt s := by
  obtain ⟨s₀,h₀,h⟩ := marked_lower
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨R,a,γ,hR,ha,hγ,he⟩ := h s hs
  refine ⟨R,a,γ,hR,ha,hγ,?_⟩
  filter_upwards [he] with L hL
  intro r hr hu
  obtain ⟨hp,hw⟩ := hL r hr hu
  exact ⟨hp,fun i => (hw i).trans (div_le_div_of_nonneg_right
    (giant_self_le L hr.le (beta_pos (h₀.trans_le hs) hr).le i _) (Nat.cast_nonneg _))⟩

end ScaleChoice

theorem winding_uniform : WQ := by
  apply uniform_reduction.mpr
  obtain ⟨s₀,h₀,hs⟩ := ScaleChoice.uniform_lower
  refine ⟨s₀,h₀,fun s ht => ?_⟩
  obtain ⟨R,a,g,hR,ha,_,he⟩ := hs s ht
  exact ⟨R,a,hR,ha,he.mono fun _ h r hr hu => (h r hr hu).2⟩

theorem winding_fixed_of_uniform : W3 := winding_uniform.fixed

end Mott.Wind
