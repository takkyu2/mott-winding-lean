module

public import Winding.CertMesh
public import Winding.MacroTransfer

/-! # Passing the same-cycle gain to physical hop times -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Recorder Spec
variable {L H m N M d g₀ u₀ z₀ : ℕ} {ξ γ J s r w : ℝ} {ℓ : Layout H}
  {τ : Type} [NeZero L]

theorem macro_from_mesh [DecidableEq τ] [Fintype τ]
    (hξ : 0 < ξ) (hj : 0 ≤ J) (hγ : 0 < γ)
    (T : MeshSize s r w m) (hL : 3 ≤ L) (i : Axis)
    (hc : Climb ℓ g₀ u₀ z₀ L) (cal : Calendar τ m d) (α : Stamp N M ≃ τ)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) →
      ∃ a : Fin (L^3), ∃ hk : 2 ≤ L^3, ∀ j,
        γ/2 ≤ meshFraction α cal hk hL le_rfl P ℓ j a J ξ) :
    macroGain ℓ ξ γ J * L ≤ exactMean squares (sizeCut (L^3) (ξ/3)) L r (beta s r) i := by
  have hw : 0 ≤ w := by linarith only [T.lower]
  rw [T.length]
  refine ge_of_tendsto (Recorder.mesh_limit squares _ hL le_rfl m 0 T.pos.le hw i) ?_
  filter_upwards [hb] with n hn
  obtain ⟨h,P,hp⟩ := project_uniform T hL n
  obtain ⟨a,hk,ha⟩ := hn h P hp
  exact macro_mesh hc hξ hj hγ cal α hk hL le_rfl P T.pos.le hw i a (ha i)

def macroAt (s : ℝ) :=
  ∃ R δ a : ℝ, 0 < R ∧ 0 < δ ∧ 0 < a ∧ ∀ᶠ L : ℕ in atTop,
    ∀ r, 0 < r → r ≤ R → ∀ i, a * L ≤ exactMean squares (sizeCut (L^3) δ) L r (beta s r) i

theorem physical_macro (h : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → macroAt s) :
    MacroMoment := by
  obtain ⟨s₀,h₀,h⟩ := h
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨R,δ,a,hR,hδ,ha,he⟩ := h s hs
  obtain ⟨l,hl⟩ := eventually_atTop.mp he
  refine ⟨R,δ,a,max 3 l,hR,hδ,ha,le_max_left _ _,fun L hL U t β hu ht hb hv hr => ?_⟩
  obtain ⟨hl₀,hL'⟩ := max_le_iff.mp hL
  have hp : 0 < L := by omega
  refine ⟨Time.timed_probability hp hu ht.le hb,fun i =>
    ⟨Time.macro_integrable hp hu ht.le hb δ i,?_⟩⟩
  have he' : β * U = beta s (t/U) := by rw [← hv,beta]; field_simp
  rw [macro_integral hl₀ hu ht.le hb,he']
  exact hl L hL' _ (div_pos ht hu) hr i

end Mott.Wind
