module

public import Winding.Input

/-! # Transport in a compressed time window -/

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


def readyAt (α : Stamp N M ≃ τ) (h : Stamp N M) (a : Fin p) :=
  D.active (opening B α h) a

def potential (α : Stamp N M ≃ τ) (δ : Site L) (h : Stamp N M) (a : Fin p) :=
  D.reading δ (opening B α h) a

theorem enter (ho : Ordered B α) (ha : valid (B := B) δ a) (hh : D.active (0,0) a) :
    D.readyAt α (0,0) a ∧ D.potential α δ (0,0) a = D.reading δ (0,0) a := by
  refine D.flight (by rw [serial_zero]; exact Nat.zero_le _) ha hh ?_
  intro u _ hu j hi
  have ht : u = (B.path j).a := (B.input_iff.mp hi).1
  rw [ht] at hu
  have hf := ho.later hu
  rw [serial_zero] at hf
  omega

omit [NeZero L] [Fintype τ] in
theorem untouched (hi : ∀ j, ¬InputOf (D.board α) j (h,a)) (ht : h ≠ terminal N M)
    (he : ((D.board α).run D.c (h,a)).2 = b) : a = b := by
  let G := B.boardStage α D.aligned.follows
  have hf : G.flip D.c (h,a) = (h,a) :=
    G.flip_other D.c _ (fun j he => hi j (Or.inl he.symm)) (fun j he => hi j (Or.inr he.symm))
  change (dial (seamOnly N M (Mott.turn D.π)) (G.flip D.c (h,a))).2 = b at he
  rw [hf] at he
  change (seamOnly N M (Mott.turn D.π) h.1 h.2) a = b at he
  simpa only [seamOnly,Prod.mk.eta,ite_eq_right ht,Perm.one_apply] using he

theorem depart (ho : Ordered B α) (ht : serial h + 1 = serial k)
    (ha : valid (B := B) δ a) (hh : D.readyAt α h a)
    (hi : ∀ j, ¬InputOf (D.board α) j (h,a)) (he : ((D.board α).run D.c (h,a)).2 = b) :
    D.readyAt α k b ∧ D.potential α δ k b = D.potential α δ h a := by
  rw [← D.untouched hi (serial_bound (show serial h < serial k by omega)) he]
  refine D.flight (ho.rising (show serial h < serial k by omega)).le ha hh ?_
  intro u hl hu j hj
  have hu' : u = (B.path j).a := (B.input_iff.mp hj).1
  rw [hu'] at hl hu
  exact hi j (D.board_input hj (ho.catches ht hl hu))

omit [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem only (hi : B.Input j (markPort D.π l a))
    (ht : l.1 = l'.1) (hne : serial l ≠ serial l') (j' : B.Mark) :
    ¬ B.Input j' (markPort D.π l' a) := by
  intro hi'
  have hh := (B.name_unique D.aligned.follows hi hi' ht (by simp [past,markPort])).2
  exact hne (congrArg (fun v => serial v.1) hh)

theorem before_contact (ha : valid (B := B) δ a) (hh : D.readyAt α h a)
    (hi : InputOf (D.board α) j (h,a)) :
    D.active (B.path j).a a ∧ D.reading δ (B.path j).a a = D.potential α δ h a := by
  obtain ⟨hj,hj'⟩ := D.fine_input hi
  have h₁ : (B.path j).a.1 = (opening B α h).1 := by rw [gate_stamp B α,hj]
  refine D.flight (opens_before _ _ h₁.symm rfl) ha hh ?_
  intro u hl hu
  exact D.only hj' (le_antisymm (h₁.trans_le (layer_le_of_serial hl))
    (layer_le_of_serial hu.le)) (ne_of_gt hu)

theorem touch_gap (ha : valid (B := B) δ a) (hb : valid (B := B) δ b)
    (hh : D.readyAt α h a) (hg : D.readyAt α h b)
    (hi : InputOf (D.board α) j (h,a)) (hi' : InputOf (D.board α) j (h,b)) :
    (D.potential α δ h a - D.potential α δ h b)^2 ≤ 2*D.drop j := by
  obtain ⟨h₁,h₂⟩ := D.before_contact ha hh hi
  obtain ⟨h₃,h₄⟩ := D.before_contact hb hg hi'
  rw [← h₂,← h₄]
  exact D.gap h₁ h₃ (D.fine_input hi).2 (D.fine_input hi').2 δ

theorem past_contact (ho : Ordered B α) (ht : serial h + 1 = serial k)
    (ha : valid (B := B) δ a) (hb : valid (B := B) δ b) (hh : D.readyAt α h a)
    (hi : InputOf (D.board α) j (h,a)) (he : ((D.board α).run D.c (h,a)).2 = b) :
    D.readyAt α k b ∧ (D.potential α δ h a - D.potential α δ k b)^2 ≤ D.drop j := by
  obtain ⟨hj,hj'⟩ := D.fine_input hi
  obtain ⟨hw,hr⟩ := D.before_contact ha hh hi
  obtain ⟨hf,hi'⟩ := D.flip_match hi (serial_bound (show serial h < serial k by omega)) he
  have hlt := ho.before_next ht hj
  have hn := serial_bound hlt
  have h₁ := D.advances hn hf
  have h₂ := D.off_root hn b
  have h₃ := D.inside hb (tick n m (B.path j).a)
  rw [← h₁] at h₂ h₃
  have hd := D.change hw h₂ h₃ hj'
  have hw' := D.forward hw
  rw [h₁] at hd hw'
  have hi'' : D.active (tick n m (B.path j).a) b := hw'
  have h₄ : serial (tick n m (B.path j).a) ≤ serial (opening B α k) := by
    rw [serial_tick hn]; exact hlt
  suffices hz : D.active (opening B α k) b ∧
      D.reading δ (opening B α k) b = D.reading δ (tick n m (B.path j).a) b by
    exact ⟨hz.1,by rw [← hr,potential,hz.2]; exact hd⟩
  refine D.flight h₄ hb hi'' ?_
  intro u hl hu j' hv
  rw [serial_tick hn] at hl
  have ht' : u = (B.path j').a := (B.input_iff.mp hv).1
  have h₅ : serial (opening B α h) ≤ serial (B.path j).a := by
    rw [← hj]; exact opens_before _ _ (gate_stamp B α j).symm rfl
  have h₆ := ho.catches (j := j') ht (by rw [← ht']; omega) (ht' ▸ hu)
  exact D.only hi' (by rw [ht',gate_stamp B α j,gate_stamp B α j',hj,h₆])
    (by omega) j' hv

end Signal
end Mott.Wind
