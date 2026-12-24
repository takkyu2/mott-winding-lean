module

public import Mott.ClockOutlook

/-! # Separation at every sufficiently large fixed exchange time and small fixed hopping ratio -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter Chime BoxGrid Atlas
namespace Schedule

variable {b g H K a R B j k₀ M C S t v : ℕ} {σ s : ℝ}
variable {z : ℕ}

set_option exponentiation.threshold 200000

theorem Sizing.interval (h : Sizing b g K t v z H R B σ)
    (hs : 2048 ≤ s) (hl : (z:ℝ)^100000 ≤ s) (hu : s ≤ (z:ℝ)^100001) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → AtParameters s r := by
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.count_rows hl hu
  obtain ⟨d,_,δ,hδ,h₀⟩ := timing_interval hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  refine ⟨δ,hδ,fun r hp he => ?_⟩
  obtain ⟨u,m,w,hu,T,hc⟩ := h₀ r hp he
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.rate (show 0 < u by omega)).ne'
  have hh : (M+1)*(N+1) = (M+1)*R*u := by rw [Nat.mul_assoc,hn]
  have hs' : 0 < s := lt_of_lt_of_le (by norm_num) hs
  exact ⟨by unfold beta; positivity,hc,
    (h.base hr).macroscopic T (h.sheet hr hn.symm) (h.outlook hr hu) hh⟩

theorem complete : Separation3D := by
  obtain ⟨b,g,σ,hb⟩ := radix_exists
  obtain ⟨T,hT⟩ := eventually_atTop.mp (sizing hb)
  obtain ⟨s₁,h₁⟩ := eventually_atTop.mp (scale_time (by decide : 0 < 100000) T)
  refine ⟨max 2048 s₁,lt_of_lt_of_le (by norm_num) (le_max_left _ _),fun s hs => ?_⟩
  obtain ⟨t,ht,hl,hu⟩ := h₁ s ((le_max_right _ _).trans hs)
  obtain ⟨K,v,z,H,R,B,h⟩ := hT t ht
  apply h.interval ((le_max_left _ _).trans hs)
  · rwa [h.power,Nat.cast_pow,Nat.cast_ofNat]
  rwa [h.power,Nat.cast_pow,Nat.cast_ofNat]

end Schedule
end Mott
