module

public import Winding.Resistance

/-! # From the band probability to the actual continuous-time self term -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s₁ t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

open Filter
variable [NeZero (3*H)] {Q V : ℕ} {s q D r h w γ ζ : ℝ}
  {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}

def gain (ℓ : Layout H) (γ : ℝ) := γ / (4 * resistance ℓ)

omit [NeZero L] [NeZero (3*H)] in
theorem gain_pos (hγ : 0 < γ) (ℓ : Layout H) : 0 < gain ℓ γ :=
  div_pos hγ (mul_pos (by norm_num) (resistance_pos _))

theorem from_band [DecidableEq τ] [Fintype τ] {ξ : ℝ} (hξ : 0 ≤ ξ)
    (T : MeshSize s r w m) (hL : 3 ≤ L) (i : Axis)
    (garden : Garden H L) (hz : ℓ.zoned L) (ho : ℓ.o = fun _ => 2)
    (hc : Climb ℓ g₀ u₀ z₀ L)
    (cal : Calendar τ m d) (α : Stamp N M ≃ τ)
    (ht : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hb : ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) →
      ∃ a : Fin (L^3), ∃ hk : 2 ≤ L^3, ∀ j,
        γ/2 ≤ meshBelt garden α cal hk hL le_rfl P ℓ j a ξ) :
    gain ℓ γ ≤ classI L (giantFlag ξ) r (beta s r) i / L := by
  have hw : 0 ≤ w := by linarith only [T.lower]
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hl,T.length]
  refine ge_of_tendsto (class_limit (giant_central _ ξ) hL le_rfl m 0 T.pos.le hw i) ?_
  filter_upwards [hb] with n hn
  obtain ⟨h,P,hp⟩ := project_uniform T hL n
  obtain ⟨a,hk,ha⟩ := hn h P hp
  have hd := resistance_pos ℓ
  have he := (mul_le_mul_of_nonneg_left (ha i) hl.le).trans
    (mesh_energy hc ho hz cal ht hk hL le_rfl P T.pos.le hw hξ garden i a)
  rw [gain,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [he]

theorem giant_from_box {ξ : ℝ} (T : Timing s r q V Q b d m w) (hL : 3 ≤ L)
    (garden : Garden H L) (hz : ℓ.zoned L) (ho : ℓ.o = fun _ => 2)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g₀ u₀ z₀ L)
    {N' : ℕ} {r' : ℝ} (hx : ClimbExtra ℓ N' M z₀ (2*Catalogue.comparison) ε r')
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hl : MarkedBox L m r w γ ζ ξ ℓ (212*u₀)) (hξ : 0 ≤ ξ)
    (hγ : 0 < γ) (hfee : 2*chartCost ℓ.b / γ ≤ z₀) (i : Axis) :
    gain ℓ γ ≤ classI L (giantFlag ξ) r (beta s r) i / L :=
  from_band hξ T.mesh hL i garden hz ho hc T.blocks.calendar (readout he) (T.blocks.ordered he)
    (belt_positive T hL garden hz hu he hs hc hx e hl hγ hfee)

theorem current_from_box (T : Timing s r q V Q b d m w) (hL : 3 ≤ L)
    (garden : Garden H L) (hz : ℓ.zoned L) (ho : ℓ.o = fun _ => 2)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g₀ u₀ z₀ L)
    {N' : ℕ} {r' : ℝ} (hx : ClimbExtra ℓ N' M z₀ (2*Catalogue.comparison) ε r')
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hl : LargeBox L m r w γ ζ ℓ (212*u₀))
    (hγ : 0 < γ) (hfee : 2*chartCost ℓ.b / γ ≤ z₀) (i : Axis) :
    gain ℓ γ ≤ I L r (beta s r) i / L := by
  have hm : MarkedBox L m r w γ ζ 0 ℓ (212*u₀) := by
    filter_upwards [hl] with n hn
    intro v P hv
    obtain ⟨a,ha⟩ := hn v P hv
    refine ⟨a,ha.trans (P.law.eval_mono fun x _ => ?_)⟩
    rw [markedBox,mul_zero,zero_mul,ite_eq_left (Nat.cast_pos.mpr (orbit_positive _ _))]
  exact (giant_from_box T hL garden hz ho hu he hs hc hx e hm le_rfl hγ hfee i).trans
    (div_le_div_of_nonneg_right (giant_self_le L T.mesh.pos.le
      (by rw [T.mesh.length]; exact mul_nonneg (by positivity) (by linarith [T.mesh.lower]))
      i 0) (Nat.cast_nonneg _))

end Mott.Wind
