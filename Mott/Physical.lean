module

public import Mott.Sheet
public import Mott.Incidence

/-! # A simultaneous season and spatial cut control in every admitted physical window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)] [NeZero p] [DecidableEq τ]


variable [Fintype τ]

open Atlas


def Atlas.Layout.tested (ℓ : Layout H) (g : Garden H L) (cal : Calendar τ m d)
    (hk : 2 ≤ K) (hL : 3 ≤ L) (G : Programme τ (M+1) R b k₀ j)
    (θ : ℝ) (bag : Finset (Film (Site L) K n m)) (X : Point) :=
  X ∈ ℓ.blocks → cal.pass hk hL (g.scene X).window
    (G.passes (g.scene X).lens (tolerance ℓ.K) ℓ.a θ) bag

def Atlas.Layout.zoned (ℓ : Layout H) (L : ℕ) :=
  ∀ X ∈ ℓ.blocks, Zone H L X

namespace Book
variable (B : Book τ L K n m p d) (g : Garden H L) (α : Stamp N M ≃ τ)
  {π : Reel p n m} (ha : B.Aligned π) {ℓ : Layout H} {A : Point → Prop}

omit [NeZero p] [DecidableEq τ] in
theorem screens (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hA : A = ℓ.tested g B.cal B.two B.large (hu.plan.run α) θ B.bag) :
    ∃ w : Point → τ → Chime (3*H), ∀ X, ℓ.useful A X →
      Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (w X ∘ α) ∧ B.Shows (g.scene X) (w X) := by
  have hh (X) : ∃ x : τ → Chime (3*H), ℓ.useful A X →
      Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (x ∘ α) ∧ B.Shows (g.scene X) x := by
    by_cases h : ℓ.useful A X
    · have ht := accepted h
      rw [hA] at ht
      obtain ⟨x,hx,hf⟩ := B.display (F := g.scene X) (hu.plan.run α) (ht h.1)
      exact ⟨x,fun _ => ⟨hu.plan.screen α hx,hf⟩⟩
    exact ⟨fun _ => none,fun he => (h he).elim⟩
  exact Classical.skolem.mp hh

theorem physical (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hr : RangeOK ℓ C S M)
    (hA : A = ℓ.tested g B.cal B.two B.large (hu.plan.run α) θ B.bag) :
    ∃ w, (B.landscape g α ha w).Season ℓ (ℓ.useful A) C S ε ∧
      (B.landscape g α ha w).Fence (ℓ.useful A) (inner L) := by
  obtain ⟨w,hw⟩ := B.screens g α hu hA
  let F := B.landscape g α ha w
  have hs (X) (h : ℓ.useful A X) : F.Sound ℓ.B X := by
    rw [hu.speed]; exact B.sound g α ha w (hz _ h.1) (hw X h).2 (hw X h).1
  refine ⟨w,⟨hs,?_,?_,?_⟩,B.fence g α ha w ?_⟩
  · intro X hX Z hZ hn
    exact B.disjoint_seen α (hw X hX).2 (hw Z hZ).2
      (g.scene_far (hz X hX.1) (hz Z hZ.1) hn) g.side
  · intro X hX
    exact (F.works_event (hw X hX).1.chance).trans hu.risk
  · intro z h₁ h₂
    exact (hs _ h₂).entry h₁ hu hr (hw _ h₂).1
  intro x hx
  exact B.shown_regular g w (hz _ hx.1) (hw _ hx).2

end Book
end Mott
