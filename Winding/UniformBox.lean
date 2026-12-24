module

public import Winding.LargeBox
public import Winding.UniformCut

/-! # The volume is fixed before the physical clocks and mesh are chosen -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

open scoped Topology
variable {s w : ℝ} {m : ℕ}

theorem effective_time (T : MeshSize s r w m) (n : ℕ) :
    1 ≤ w/((n+1:ℕ):ℝ) * (((n+1)*(m+1):ℕ):ℝ) * r^2 := by
  rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [T.balance,T.time]

theorem mesh_light (hL : 3 ≤ L) (T : MeshSize s r w m) :
    ∀ᶠ n : ℕ in atTop, Economy.Light L r (w/((n+1:ℕ):ℝ)) := by
  have hs : 512*r ≤ 1 := by
    have hh := T.small
    unfold strength rateRadius at hh
    have he := Real.exp_le_one_iff.mpr (by norm_num : -((1024:ℝ)/8)-3 ≤ 0)
    linarith only [hh,he]
  have hw : 0 < w := by linarith only [T.lower]
  have ht : Tendsto (fun n : ℕ => w / ((n+1:ℕ):ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => ?_)⟩
    · exact (tendsto_const_nhds (x := w)).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact Set.mem_Ioi.mpr (by positivity)
  exact ht.eventually (Economy.light_right (by omega) T.pos hs)

theorem uniform_volume (hb : Base ℓ g M C S ε)
    (F : Markers H M (coverCost ℓ.b) ζ) (ht : 1024*ε ≤ ζ) (hz : ζ < 1) (Y : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∃ _ : NeZero L, ∃ u z d', ∃ he : (210*g)*u ≤ d',
      Climb (ℓ.resize he) g u z L ∧ ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1 ∧ Y ≤ z ∧
      ∀ {s r q : ℝ} {V Q b₀ d m : ℕ} {w : ℝ} {N R k₀ j : ℕ} {θ : ℝ},
      Timing s r q V Q b₀ d m w →
      Sheet ℓ N M R b₀ k₀ j C S θ ε → Outlook ℓ M R b₀ k₀ j V θ q ε →
      (M+1)*(N+1) = Q*b₀ → LargeBox L m r w (F.b/F.K) ζ (ℓ.resize he) (212*u) := by
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  have hh := ℓ.width
  filter_upwards [extended hb 0 hd zero_lt_one le_rfl
    (max Y (max (F.K:ℝ) (max (2/F.b) (2/F.x)))),eventually_ge_atTop (3*H),
    eventually_ge_atTop 3] with L he hL hl
  obtain ⟨u,z,d',hd',h,e,hu⟩ := he
  obtain ⟨hy,hu⟩ := max_le_iff.mp hu
  obtain ⟨hk,hu⟩ := max_le_iff.mp hu
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hu
  let : NeZero L := ⟨by omega⟩
  let : NeZero (3*H) := ⟨by omega⟩
  refine ⟨inferInstance,u,z,d',hd',h,e,hy,?_⟩
  intro s r q V Q b₀ d m w N R k₀ j θ T hs ho hc
  have hz' := h.realpos
  have ht' := step_small w (show 0 < 1/(z:ℝ)^1024 by positivity)
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop m,
    (tendsto_add_atTop_nat 1).eventually ht',mesh_light hl T.mesh] with n hn hm hw hv
  intro v P hP
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hl 3; omega
  have hp : 0 ≤ price L := mul_nonneg hd.le (sq_nonneg _)
  let B := Panel.actual P le_rfl hP hp T hK hl (by omega) hm ⟨hh,hL⟩
    (zone_of_size rfl h.short) (outlook_resize ho hd') hc (hs.resize hd') (hb.costs hd' h e)
  exact dense_uniform h (e.resize hd') F (Nat.cast_le.mp hk) ht hz h₁ h₂ B hl hw
    T.mesh.pos T.mesh.at_most_one hv (effective_time T.mesh n)

end Mott.Wind
