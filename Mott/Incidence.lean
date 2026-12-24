module

public import Mott.Plot
public import Mott.Crossing
public import Mott.Radial

/-! # Physical names and the cut property on the compressed register -/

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

namespace Book
variable (B : Book τ L K n m p d) (g : Garden H L) (α : Stamp N M ≃ τ)
  {π : Reel p n m} (ha : B.Aligned π) (w : Point → τ → Chime (3*H))
  {X Z x y : Point} {ℓ : Atlas.Layout H} {A : Point → Prop}


def landscape : Atlas B.Mark p N M H where
  machine := B.switchboard α ha.follows
  clock := (B.boardStage α ha.follows).clocked (turn π)
  home i := coords (B.address i)
  name x := B.name (wrap L x)
  time X := w X ∘ α
  pick X := B.scanner α (g.scene X)

omit [NeZero (3*H)] in
theorem fence (hr : ∀ x, A (parent H x) → B.Regular (wrap L x)) :
    (B.landscape g α ha w).Fence A (inner L) := by
  intro Q hi hq z v hl hz hv
  have hm : B.Watched (Q ∘ coords) := by
    intro s t ht hs hn
    have he := coords_near (hi _ hs) ht
    have hh := hq _ _ hs hn he
    have h₁ := hr _ hh.center
    have h₂ := hr _ (hh _ (he.mono g.side))
    rw [wrap_coords] at h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨hr',hedge⟩ := B.watch_leads ha hm hl hz hv
  refine ⟨?_,coords_near (hi _ hz) hedge⟩
  change z.2 = B.name (wrap L (coords (B.address z.2)))
  rw [wrap_coords]
  exact B.name_address hr'

omit [NeZero p] [DecidableEq τ] in
theorem shown_regular (hz : Zone H L (parent H x))
    (hf : B.Shows (g.scene (parent H x)) (w (parent H x))) :
    B.Regular (wrap L x) := hf.1 _ (g.middle hz)

theorem sound (hz : Zone H L X) (hf : B.Shows (g.scene X) (w X))
    (hp : Screen R b k₀ j k a θ (w X ∘ α)) :
    (B.landscape g α ha w).Sound (256*R) X := by
  let F := B.landscape g α ha w
  have he : F.seats X = B.label (g.scene X) := by
    funext u; change B.name (wrap L (venue H X u)) = _
    rw [← g.scene_loc]; rfl
  refine ⟨hz.pad,hp.pace,?_,?_⟩
  · rw [show (B.landscape g α ha w).seats X = _ from he]
    exact B.view α ha hf
  intro u hu
  change coords (B.address (F.seats X u)) = _
  rw [he,label,address,B.name_site (hf.1 _ ((g.scene X).at_window hu)),g.flat hz]

end Book
end Mott
