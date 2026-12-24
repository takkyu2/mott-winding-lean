module

public import Winding.CertRow

/-! # Representing every contact and every detour on the same class of enlarged supports -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}


theorem contact_rep (ho : Ordered B α) (hw : Observed (D.board α) D.c f 0 word V)
    (hf : ∀ q, Interior q 2 → D.reliable α H V δ s (f q))
    (hu : Interior u (V+2)) (hq : Interior q (V+2))
    (hh : D.active (0,0) (f u)) (hh' : D.active (0,0) (f q)) (hm : Contact word u q) :
    D.family α H V s (2*V+2) (D.origin δ (f u)) (D.origin δ (f q)) := by
  obtain ⟨l,j,ha,hb⟩ := hw.find_contact hu hq hm
  obtain ⟨hr,hu'⟩ := D.drift_rep ho hw hf hu hh l
  obtain ⟨hr',hq'⟩ := D.drift_rep ho hw hf hq hh' l
  have hv := hf _ (hu.shift (Nat.add_le_add_right (hw.pace.prefix l.val u) 2))
  have hz := hf _ (hq.shift (Nat.add_le_add_right (hw.pace.prefix l.val q) 2))
  have hg := D.meet_rep (D.links_mem hv.1 hv.2 ha) hv.1.valid hz.1.valid hr hr' ha hb
  exact ((hu'.trans hg).trans hq'.symm).bound (by omega)

theorem detour_rep [NeZero T] (ho : Ordered B α)
    (hv : View (D.board α) f histo P) (hc : Clocked (D.board α))
    (hf : ∀ q, Interior q 2 → localName (B := B) H δ s (f q))
    (hs : Slow (forwardList histo 0) V) (hw : Working histo P (scanRow 0) k₀ a₀ D.c)
    (hu : Interior u (9*V+2)) (hq : separation u q ≤ V)
    (hm : D.active (0,0) (f u)) (hm' : D.active (0,0) (f q))
    {A : Finset (Site T)} (ha : A.card+2 ≤ k₀)
    (he : ∀ v, separation u v ≤ 8*V → (v ∈ A ↔ ¬D.active (0,0) (f v))) :
    D.family α H V s (Cert.price V a₀ (2*V+2)) (D.origin δ (f u)) (D.origin δ (f q)) := by
  obtain ⟨y,hp,hg⟩ := hw
  have hw' := hv.observe hc hp hs
  let W := fun v => separation u v ≤ 8*V ∧ D.active (0,0) (f v)
  have hf' (z) (hz : Interior z 2) : D.reliable α H V δ s (f z) :=
    ⟨hf _ hz,D.rail_short hv hs hz⟩
  have hh (v z) (hv : W v) (hz : W z) (hc' : Contact (filmWord histo 0 y) v z) :
      D.family α H V s (2*V+2) (D.origin δ (f v)) (D.origin δ (f z)) := by
    have hv' := hv.1
    have hz' := hz.1
    exact D.contact_rep ho hw' hf' (hu.shift (by omega)) (hu.shift (by omega)) hv.2 hz.2 hc'
  have h₁ : u ∉ A := fun h => (he u (by simp)).mp h hm
  have h₂ : q ∉ A := fun h => (he q (by omega)).mp h hm'
  exact Cert.detour (F := fun v => D.origin δ (f v)) hg hw'.pace hh ha
    (fun z h h' => ⟨h,by_contra fun hz => h' ((he z h).mpr hz)⟩) h₁ h₂ hq

end Signal
end Mott.Wind
