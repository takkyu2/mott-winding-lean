module

public import Winding.CertBridge

/-! # A monotone test for the existence of consistent local representatives -/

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


variable {U U' Z Z' : Finset (Port p n m)} {e e' : Samples ℓ}
  {A₁ A₂ : Finset (Samples ℓ)}

def record (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) (U : Finset (Port p n m)) :=
  U ∩ D.key α H ℓ.B s

def Permit (α : Stamp N M ≃ τ) (ℓ : Layout H) (U : Finset (Port p n m)) (s : Site L) :=
  ∀ y, separation s y ≤ 2 → ∀ t, separation y t ≤ 1 →
    D.bridge α ℓ y t (D.record α ℓ y U) (D.record α ℓ t U)

def quality (α : Stamp N M ≃ τ) (ℓ : Layout H) (U : Finset (Port p n m)) (s : Site L) : ℕ :=
  if D.Permit α ℓ U s then 1 else 0

theorem quality_le (α : Stamp N M ≃ τ) (ℓ : Layout H) (U : Finset (Port p n m)) (s : Site L) :
    D.quality α ℓ U s ≤ 1 := by unfold quality; split <;> simp

theorem quality_mono (hu : U ⊆ U') (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) :
    D.quality α ℓ U s ≤ D.quality α ℓ U' s := by
  by_cases h : D.Permit α ℓ U s
  · have h' : D.Permit α ℓ U' s := fun y hy t ht =>
      D.bridge_mono (h y hy t ht) (inter_subset_inter hu (Subset.refl _)) (inter_subset_inter hu (Subset.refl _))
    simp [quality,h,h']
  simp [quality,h]

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {A : Point → Prop}

theorem stands_local (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Checks B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (10*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ A X) (coords (s-δ))) :
    (∃ e, D.stands α ℓ s (D.record α ℓ s D.wire) e) ∧ Many (D.votes ℓ s) := by
  have hh : Many (D.votes ℓ s) := D.votes_many ho hz hp (fun _ h => hx _ (h.mono (by omega)))
  obtain ⟨e,he⟩ := hh.member
  exact ⟨⟨e,D.votes ℓ s,hh,fun e' he' => D.within_rep ho hz hp hx he he'⟩,hh⟩

theorem bridge_local (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Checks B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (11*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ A X) (coords (s-δ))) (ht : separation s t ≤ 1) :
    D.bridge α ℓ s t (D.record α ℓ s D.wire) (D.record α ℓ t D.wire) := by
  have hh := ℓ.gap
  have hg := ℓ.speed
  have hn := separated_local ((center_pad (hz _ hx.center.1) g.side).mono (by omega)) ht
  have hs : Safe H (10*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ A X) (coords (s-δ)) := fun _ h => hx _ (h.mono (by omega))
  have hy := hx.shift hn (by omega : 1 + 10*ℓ.B ≤ 11*ℓ.B)
  obtain ⟨h₁,ha⟩ := D.stands_local ho hz hp hs
  obtain ⟨h₂,hb⟩ := D.stands_local ho hz hp hy
  refine ⟨h₁,h₂,_,_,ha,hb,fun e he e' he' => ?_⟩
  exact (D.votes_rep ho hz hp hs ht he he').mono (fun ω hw => subset_union_left.trans hw)
    (Subset.refl _) le_rfl

theorem quality_one (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Checks B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (12*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ A X) (coords (s-δ))) :
    D.quality α ℓ D.wire s = 1 := by
  apply ite_eq_left
  intro y hy t ht
  have := ℓ.gap
  have := ℓ.speed
  have hn := separated_local ((center_pad (hz _ hx.center.1) g.side).mono (by omega)) hy
  exact D.bridge_local ho hz hp (hx.shift hn (by omega : 2 + 11*ℓ.B ≤ 12*ℓ.B)) ht

theorem quality_patch (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Patch B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (12*ℓ.B) (intact ℓ A) (coords (s-δ))) :
    D.quality α ℓ D.wire s = 1 :=
  D.quality_one (A := intact ℓ A) (g := g) (w := w) (δ := δ) ho hz
    ⟨fun X h => hp.fit X h.2,fun X h => hp.shows X h.2⟩
    (fun y h => ⟨(hx y h).1,hx y h⟩)

end Signal
end Mott.Wind
