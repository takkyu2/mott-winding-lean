module

public import Winding.BackSeat

/-! # Reversing an observed gate even in the last trial -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Back
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal Lines
variable {D D' : Signal B}
variable {T V k₀ a₀ q₀ r₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable {F : Atlas B.Mark p N M H} {A : Point → Prop}

omit [NeZero L] [Fintype τ]

theorem invert (D : Signal B)
    (hi : InputOf (D.board α) j (h,a))
    (hb : valid (B := B) δ b)
    (he : ((D.board α).run D.c (h,a)).2 = b) :
    B.contacts.flip D.c (markPort D.π (B.path j).a b) = markPort D.π (B.path j).a a ∧
    B.Input j (markPort D.π (B.path j).a b) := by
  let G := B.boardStage α D.aligned.follows
  have hn : G.flip D.c (h,a) = (h,b) := by
    have h' : G.stepAt D.c h a = b := by
      change (dial (seamOnly N M (Mott.turn D.π)) (G.flip D.c (h,a))).2 = b at he
      rw [← G.step_apply] at he
      change (seamOnly N M (Mott.turn D.π) h.1 h.2) (G.stepAt D.c h a) = b at he
      suffices hh : (seamOnly N M (Mott.turn D.π) h.1 h.2) b = b from
        (seamOnly N M (Mott.turn D.π) h.1 h.2).injective (he.trans hh.symm)
      obtain ⟨s,hs,_,rfl⟩ := hb
      unfold seamOnly
      split
      · exact B.fixed_name D.aligned hs
      rfl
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
  exact ⟨by rw [← hf,Pairs.flip_invol],hf ▸ B.flip_input D.c (D.fine_input hi).2⟩



def continues (D : Signal B) (α : Stamp N M ≃ τ) (l : Stamp n m) (a : Fin p) (r : ℕ) :=
  ∀ j : B.Mark, serial (B.path j).a < serial l →
    B.Input j (markPort D.π (B.path j).a a) → serial (moment B α j) < r

omit [DecidableEq τ] in
theorem first (D : Signal B) (α : Stamp N M ≃ τ) (l : Stamp n m) (a : Fin p)
    (hist : Stamp N M → Chime T) : continues D α l a (whole hist).length :=
  fun _ _ _ => cut_length _ _

omit [DecidableEq τ] in
theorem before (ho : Ordered B α) (hi : B.Input j (markPort D.π (B.path j).a a)) :
    continues D α (B.path j).a a (serial (moment B α j)) :=
  fun _ ht hi' => earlier D ho hi hi' ht

omit [DecidableEq τ] in
theorem skip (ht : l ≠ terminal n m)
    (hc : continues D α (tick n m l) a r₀) : continues D α l a r₀ := by
  intro j h hi
  exact hc j (h.trans (by rw [serial_tick ht]; omega)) hi

end Mott.Wind.Back
