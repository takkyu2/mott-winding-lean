module

public import Winding.ScreenAt

/-! # Identifying each local circuit in the same physical register

The screening and soundness arguments adapt Mott/Physical.lean and Mott/Incidence.lean.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

variable [NeZero K] [NeZero (3*H)] [NeZero p] [DecidableEq τ] [Fintype τ]
variable (B : Book τ L K n m p d) (garden : Garden H L) (off : Site L) (α : Stamp N M ≃ τ)
  {π : Reel p n m} (ha : B.Aligned π) (w : Point → τ → Chime (3*H))


def localAtlas : Atlas B.Mark p N M H where
  machine := B.switchboard α ha.follows
  clock := (B.boardStage α ha.follows).clocked (Mott.turn π)
  home i := coords (B.address i - off)
  name x := B.name (wrap L x+off)
  time X := w X ∘ α
  pick X := B.scanner α (sceneAt garden off X)

omit [NeZero (3*H)] [Fintype τ] in
theorem local_seats (X : Point) :
    (localAtlas B garden off α ha w).seats X = B.label (sceneAt garden off X) := by
  funext u
  change B.name (wrap L (venue H X u)+off) = _
  rw [←local_loc garden]
  rfl

omit [Fintype τ] in
theorem local_sound (hz : Zone H L X) (hf : B.Shows (sceneAt garden off X) (w X))
    {k : ℕ} (hp : Screen R b k₀ j k a θ (w X ∘ α)) :
    (localAtlas B garden off α ha w).Sound (256*R) X := by
  refine ⟨hz.pad,hp.pace,?_,?_⟩
  · rw [local_seats]
    exact B.view α ha hf
  intro u hu
  change coords (B.address ((localAtlas B garden off α ha w).seats X u) - off) = _
  rw [local_seats,Book.label,Book.address,B.name_site (hf.1 _ ((sceneAt garden off X).at_window hu)),
    local_flat hz]

omit [NeZero p] [DecidableEq τ] in
theorem screenAt (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hA : A = testedAt ℓ garden off B.cal B.two B.large (hu.plan.run α) θ B.bag) :
    ∃ w : Point → τ → Chime (3*H), ∀ X, ℓ.useful A X →
      Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (w X ∘ α) ∧ B.Shows (sceneAt garden off X) (w X) := by
  have hh (X) : ∃ x : τ → Chime (3*H), ℓ.useful A X →
      Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (x ∘ α) ∧ B.Shows (sceneAt garden off X) x := by
    by_cases h : ℓ.useful A X
    · have ht := accepted h
      rw [hA] at ht
      obtain ⟨x,hx,hf⟩ := B.display (F := sceneAt garden off X) (hu.plan.run α) (ht h.1)
      exact ⟨x,fun _ => ⟨hu.plan.screen α hx,hf⟩⟩
    exact ⟨fun _ => none,fun he => (h he).elim⟩
  exact Classical.skolem.mp hh


theorem at_season (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hr : RangeOK ℓ C S M)
    (hw : ∀ X, ℓ.useful A X →
      Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (w X ∘ α) ∧ B.Shows (sceneAt garden off X) (w X)) :
    (localAtlas B garden off α ha w).Season ℓ (ℓ.useful A) C S ε := by
  let F := localAtlas B garden off α ha w
  have hs (X) (h : ℓ.useful A X) : F.Sound ℓ.B X := by
    rw [hu.speed]
    exact local_sound B garden off α ha w (hz _ h.1) (hw X h).2 (hw X h).1
  refine ⟨hs,?_,?_,?_⟩
  · intro X hX Z hZ hn
    exact B.disjoint_seen α (hw X hX).2 (hw Z hZ).2
      (local_far (hz X hX.1) (hz Z hZ.1) hn) garden.side
  · intro X hX
    exact (F.works_event (hw X hX).1.chance).trans hu.risk
  · intro z h₁ h₂
    exact (hs _ h₂).entry h₁ hu hr (hw _ h₂).1

end Mott.Wind
