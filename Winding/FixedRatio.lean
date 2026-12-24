module

public import Winding.Assemble
public import Winding.BandLimit
public import Winding.Cancellation

/-! # The self-winding lower bound with a volume threshold at fixed hopping

The positive coefficient is already independent of the hopping ratio.
`Winding.Uniform` also makes the volume threshold independent of this ratio.
-/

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

def atFixed (s : ℝ) :=
  ∃ R a : ℝ, 0 < R ∧ 0 < a ∧ ∀ r, 0 < r → r ≤ R →
    ∀ᶠ L : ℕ in atTop, ∀ i, a ≤ I L r (beta s r) i / L

set_option maxHeartbeats 800000 in
theorem Fit.fixed (h : Fit b g K t v z H R B y σ)
    (hs : 2048 ≤ s) (hl : (z:ℝ)^100000 ≤ s) (hu : s ≤ (z:ℝ)^100001) :
    atFixed s := by
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.size.count_rows hl hu
  obtain ⟨F⟩ := markers h.size.height_pos M (coverCost_pos h.size.layout.base_pos) h.target_pos
  let γ := F.b/F.K
  have hγ : 0 < γ := div_pos F.amount (Nat.cast_pos.mpr F.count)
  obtain ⟨m₀,hm⟩ := (h.all_enough M (chartCount b)).exists
  obtain ⟨d,_,δ,hδ,h₀⟩ := timing_interval hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  refine ⟨δ,gain h.size.layout γ,hδ,gain_pos hγ _,?_⟩
  intro r hp he
  obtain ⟨w',m,w,hw,T,_⟩ := h₀ r hp he
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.size.rate (show 0 < w' by omega)).ne'
  have hh : (M+1)*(N+1) = (M+1)*R*w' := by rw [Nat.mul_assoc,hn]
  have hsh := h.size.sheet hr hn.symm
  have hout := h.size.outlook hr hw
  let Y := max (↑(b^(4*m₀):ℕ):ℝ) (2*chartCost b/γ)
  filter_upwards [dense_volume (h.size.base hr) T hsh hout hh F le_rfl h.target_lt Y,
    eventually_ge_atTop 3,eventually_ge_atTop (3*H)] with L hbox hL hH
  obtain ⟨inst,u,Z,d',hd,hc,hx,hy,ha⟩ := hbox
  obtain ⟨hy₁,hy₂⟩ := max_le_iff.mp hy
  let : NeZero (3*H) := ⟨by have := h.size.height_pos; omega⟩
  have hit := h.assemble hr hd hc hx hy₁ hm
  exact current_from_box (ℓ := h.size.layout.resize hd) (N := N) (M := M) (u₀ := u)
    (γ := γ) (ζ := target z) T hL ⟨h.size.height_pos,hH⟩ (zone_of_size rfl hc.short) rfl
    (outlook_resize hout hd) hh (hsh.resize hd) hc (hx.resize hd) hit ha hγ hy₂

theorem at_all_temperatures (h : Radix b g σ) :
    ∀ᶠ s : ℝ in atTop, 2048 ≤ s ∧ ∃ K t v z H R B y, Fit b g K t v z H R B y σ ∧
      (z:ℝ)^100000 ≤ s ∧ s ≤ (z:ℝ)^100001 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (fit_eventually h)
  have hf := factor_pos b
  filter_upwards [eventually_ge_atTop 2048,scale_time
    (by positivity : 0 < factor b * 100000) T] with s hs ht
  obtain ⟨j,hj,hl,hu⟩ := ht
  obtain ⟨K,v,z,H,R,B,hc⟩ := hT j hj
  refine ⟨hs,K,_,v,z,H,R,B,_,hc,?_⟩
  rw [hc.hierarchy,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← pow_mul _ (factor b) 100000,← pow_mul _ (factor b) 100001]
  exact ⟨hl,hu.trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))⟩

theorem fixed_lower : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → atFixed s := by
  obtain ⟨b,g,σ,h⟩ := radix_exists
  obtain ⟨s₀,hs⟩ := eventually_atTop.mp (at_all_temperatures h)
  refine ⟨max 2048 s₀,lt_of_lt_of_le (by norm_num) (le_max_left _ _),fun s he => ?_⟩
  obtain ⟨hl,_,_,_,_,_,_,_,_,hf,h₁,h₂⟩ := hs s ((le_max_right _ _).trans he)
  exact hf.fixed hl h₁ h₂

end ScaleChoice

theorem winding_fixed : W3 := by
  apply fixed_reduction.mpr
  obtain ⟨s₀,h₀,h⟩ := ScaleChoice.fixed_lower
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨R,a,hR,ha,he⟩ := h s hs
  exact ⟨R,hR,fun r hr h' => ⟨a,ha,he r hr h'⟩⟩

end Mott.Wind
