module

public import Winding.Volume
public import Winding.Projected

/-! # Dense cycles on a box at every sufficiently large volume and every sufficiently fine mesh -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

variable {R b₀ k₀ j V Q d m n : ℕ} {s q w θ : ℝ}

theorem extended (hb : Base ℓ g M C S ε) (N : ℕ) (hd : 0 < D) (hr : 0 < r) (hr' : r ≤ 1)
    (Y : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∃ u z d, ∃ he : (210*g)*u ≤ d,
      Climb (ℓ.resize he) g u z L ∧ ClimbExtra ℓ N M z D ε r ∧ Y ≤ z := by
  obtain ⟨y,hy⟩ := exists_nat_gt Y
  filter_upwards [hb.growing (N+y) hd hr hr'] with L hl
  obtain ⟨u,z,d,he,h,e⟩ := hl
  have hz := e.rows
  refine ⟨u,z,d,he,h,⟨e.fee,e.cost,by omega,e.slots,e.travel,e.rate,e.bound,e.back,
    e.grant,e.tiny,e.tests,e.tail,e.weight,e.hops⟩,hy.le.trans ?_⟩
  exact Nat.cast_le.mpr (by omega)

def LargeBox (L m : ℕ) (r w γ ζ : ℝ) [NeZero L] (ℓ : Layout H) (l : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∀ v : ℝ,
    ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) v (w / ((n+1:ℕ):ℝ)),
    P.Projected (L^3) (price L) →
    ∃ a : Fin (L^3), γ ≤ P.law.eval (oneBox ζ (ℓ.area L l) a)

theorem dense_volume (hb : Base ℓ g M C S ε) (T : Timing s r q V Q b₀ d m w)
    (hs : Sheet ℓ N M R b₀ k₀ j C S θ ε) (ho : Outlook ℓ M R b₀ k₀ j V θ q ε)
    (hc : (M+1)*(N+1) = Q*b₀)
    (F : Markers H M (coverCost ℓ.b) ζ) (ht : 1024*ε ≤ ζ) (hz : ζ < 1) (Y : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∃ _ : NeZero L, ∃ u z d', ∃ he : (210*g)*u ≤ d',
      Climb (ℓ.resize he) g u z L ∧ ClimbExtra ℓ N M z (2*Catalogue.comparison) ε r ∧ Y ≤ z ∧
      LargeBox L m r w (F.b/F.K) ζ (ℓ.resize he) (212*u) := by
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  have hh := ℓ.width
  filter_upwards [extended hb N hd T.mesh.pos T.mesh.at_most_one
    (max Y (max (F.K:ℝ) (max (2/F.b) (2/F.x)))),eventually_ge_atTop (3*H),
    eventually_ge_atTop 3] with L he hL hl
  obtain ⟨u,z,d',hd',h,e,hu⟩ := he
  obtain ⟨hy,hu⟩ := max_le_iff.mp hu
  obtain ⟨hk,hu⟩ := max_le_iff.mp hu
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hu
  let : NeZero L := ⟨by omega⟩
  let : NeZero (3*H) := ⟨by omega⟩
  refine ⟨inferInstance,u,z,d',hd',h,e,hy,?_⟩
  have hz' := h.realpos
  have ht' := step_small w (show 0 < 1/(z:ℝ)^1024 by positivity)
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop m,
    (tendsto_add_atTop_nat 1).eventually ht'] with n hn hm hw
  intro v P hP
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hl 3; omega
  have hp : 0 ≤ price L := mul_nonneg hd.le (sq_nonneg _)
  let B := Panel.actual P le_rfl hP hp T hK hl (by omega) hm ⟨hh,hL⟩
    (zone_of_size rfl h.short) (outlook_resize ho hd') hc (hs.resize hd') (hb.costs hd' h e)
  exact dense_cut h (e.resize hd') F (Nat.cast_le.mp hk) ht hz h₁ h₂ B hl hw

end Mott.Wind
