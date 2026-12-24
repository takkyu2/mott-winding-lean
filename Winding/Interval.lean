module

public import Winding.LargeBox
public import Mott.Separation

/-! # A positive probability independent of the hopping ratio

The volume threshold here may depend on the ratio.  The event concerns
one box chosen uniformly from a disjoint covering of a macroscopic subcube. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

open Schedule
variable {R t v B b₀ : ℕ} {σ s : ℝ}

/-- The side of the large box is H z^212 and the markers are actual labels.
Both H and the box subdivision factor are fixed before r. -/
def DenseRegime (s ζ : ℝ) : Prop :=
  ∃ H b₀ : ℕ, ∃ r₀ γ : ℝ, 0 < H ∧ 1 < b₀ ∧ 0 < r₀ ∧ 0 < γ ∧
    ∀ r, 0 < r → r ≤ r₀ → ∃ m w, MeshSize s r w m ∧
      ∀ᶠ L : ℕ in atTop, ∃ _ : NeZero L, ∃ g u z, ∃ ℓ : Layout H, ℓ.b = b₀ ∧
        Climb ℓ g u z L ∧ LargeBox L m r w γ ζ ℓ (212*u)

set_option exponentiation.threshold 200000 in
theorem dense_interval (h : Sizing b₀ g K t v z H R B σ)
    (hs : 2048 ≤ s) (hl : (z:ℝ)^100000 ≤ s) (hu : s ≤ (z:ℝ)^100001)
    (ht : 1024*(1/(z:ℝ)) ≤ ζ) (hz : ζ < 1) : DenseRegime s ζ := by
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.count_rows hl hu
  have hζ : 0 < ζ := lt_of_lt_of_le
    (mul_pos (by norm_num) (one_div_pos.mpr h.realpos)) ht
  obtain ⟨F⟩ := markers h.height_pos M (coverCost_pos h.layout.base_pos) hζ
  obtain ⟨d,_,δ,hδ,h₀⟩ := timing_interval hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  refine ⟨H,b₀,δ,F.b/F.K,h.height_pos,h.radix.base,hδ,
    div_pos F.amount (Nat.cast_pos.mpr F.count),?_⟩
  intro r hp he
  obtain ⟨w',m,w,hw,T,_⟩ := h₀ r hp he
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.rate (show 0 < w' by omega)).ne'
  have hh : (M+1)*(N+1) = (M+1)*R*w' := by rw [Nat.mul_assoc,hn]
  refine ⟨m,w,T.mesh,?_⟩
  filter_upwards [dense_volume (h.base hr) T (h.sheet hr hn.symm) (h.outlook hr hw)
    hh F ht hz 0] with L he
  obtain ⟨i,u,z',d',hd,hc,_,_,ha⟩ := he
  exact ⟨i,g,u,z',h.layout.resize hd,rfl,hc,ha⟩

theorem dense_regime (hζ : 0 < ζ) (hz : ζ < 1) :
    ∃ s₀ > 0, ∀ s, s₀ ≤ s → DenseRegime s ζ := by
  obtain ⟨b,g,σ,hb⟩ := radix_exists
  have hv := (cast_unbounded (show 1 < 2 by decide)).eventually (eventually_ge_atTop (1024/ζ))
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((sizing hb).and hv)
  obtain ⟨s₁,h₁⟩ := eventually_atTop.mp (scale_time (by decide : 0 < 100000) T)
  refine ⟨max 2048 s₁,lt_of_lt_of_le (by norm_num) (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨t,ht,hl,hu⟩ := h₁ s ((le_max_right _ _).trans hs)
  obtain ⟨⟨K,v,z,H,R,B,h⟩,he⟩ := hT t ht
  apply dense_interval h ((le_max_left _ _).trans hs) _ _ _ hz
  · rwa [h.power,Nat.cast_pow,Nat.cast_ofNat]
  · rwa [h.power,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_div_assoc,mul_one,div_le_comm₀ h.realpos hζ,h.power]
  exact he

end Mott.Wind
