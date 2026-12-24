module

public import Winding.Schedule

/-! # Matching one compressed contact with a unique physical input -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}


def board (α : Stamp N M ≃ τ) := B.switchboard α D.aligned.follows

section
omit [Fintype τ]

omit [DecidableEq τ] in
theorem source_mark (j : B.Mark) :
    markPort D.π (B.path j).a (B.source D.π j) = B.left j := by
  simp [Book.source,past,markPort]
  rfl

omit [DecidableEq τ] in
theorem sink_mark (j : B.Mark) :
    markPort D.π (B.path j).a (B.sink D.π j) = B.right j := by
  simp [Book.sink,past,markPort]
  rfl

theorem fine_input (hi : InputOf (D.board α) j (h,a)) :
    moment B α j = h ∧ B.Input j (markPort D.π (B.path j).a a) := by
  change (moment B α j,B.source D.π j) = (h,a) ∨ (moment B α j,B.sink D.π j) = (h,a) at hi
  simp only [Prod.mk.injEq] at hi
  rcases hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨h₁,Or.inl (h₂ ▸ D.source_mark j)⟩
  exact ⟨h₁,Or.inr (h₂ ▸ D.sink_mark j)⟩

theorem board_input (hi : B.Input j (markPort D.π l a)) (ht : moment B α j = h) :
    InputOf (D.board α) j (h,a) := by
  change (moment B α j,B.source D.π j) = (h,a) ∨ (moment B α j,B.sink D.π j) = (h,a)
  have he : past D.π (markPort D.π l a) = a := by simp [past,markPort]
  rcases hi with hh|hh
  · left
    rw [hh] at he
    exact Prod.ext ht he
  right
  rw [hh] at he
  exact Prod.ext ht he

theorem flip_match (hi : InputOf (D.board α) j (h,a)) (ht : h ≠ terminal N M)
    (he : ((D.board α).run D.c (h,a)).2 = b) :
    B.contacts.flip D.c (markPort D.π (B.path j).a a) = markPort D.π (B.path j).a b ∧
    B.Input j (markPort D.π (B.path j).a b) := by
  let G := B.boardStage α D.aligned.follows
  have hn : G.flip D.c (h,a) = (h,b) := by
    have h' : G.stepAt D.c h a = b := by
      change (dial (seamOnly N M (Mott.turn D.π)) (G.flip D.c (h,a))).2 = b at he
      rw [← G.step_apply] at he
      change (seamOnly N M (Mott.turn D.π) h.1 h.2) (G.stepAt D.c h a) = b at he
      simpa only [seamOnly,Prod.mk.eta,ite_eq_right ht,Perm.one_apply] using he
    rw [← G.step_apply,h']
  have hf : B.contacts.flip D.c (markPort D.π (B.path j).a a) = markPort D.π (B.path j).a b := by
    change G.left j = (h,a) ∨ G.right j = (h,a) at hi
    rcases hi with hi|hi
    · rw [← hi,Pairs.flip_left] at hn
      have hs : B.source D.π j = a := congrArg Prod.snd hi
      rw [← hs,D.source_mark]
      change B.contacts.flip D.c (B.contacts.left j) = _
      rw [Pairs.flip_left]
      split at hn <;> rename_i hh
      · rw [ite_eq_left hh,← show B.sink D.π j = b from congrArg Prod.snd hn,D.sink_mark]
        rfl
      rw [ite_eq_right hh,← show B.source D.π j = b from congrArg Prod.snd hn,D.source_mark]
      rfl
    rw [← hi,Pairs.flip_right] at hn
    have hs : B.sink D.π j = a := congrArg Prod.snd hi
    rw [← hs,D.sink_mark]
    change B.contacts.flip D.c (B.contacts.right j) = _
    rw [Pairs.flip_right]
    split at hn <;> rename_i hh
    · rw [ite_eq_left hh,← show B.source D.π j = b from congrArg Prod.snd hn,D.source_mark]
      rfl
    rw [ite_eq_right hh,← show B.sink D.π j = b from congrArg Prod.snd hn,D.sink_mark]
    rfl
  exact ⟨hf,hf ▸ B.flip_input D.c (D.fine_input hi).2⟩

end
end Signal
end Mott.Wind
