module

public import Winding.CertMeet

/-! # Passing from one observed layer to the next -/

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


theorem pass_rep (ho : Ordered B α) (ht : serial h + 1 = serial k)
    (ha : valid (B := B) δ a) (hb : valid (B := B) δ b) (hh : D.present α H V s h a)
    (hjmem : j ∈ D.links α H V s) (hi : InputOf (D.board α) j (h,a))
    (he : ((D.board α).run D.c (h,a)).2 = b) :
    D.present α H V s k b ∧ D.family α H V s 1 (D.station α δ h a) (D.station α δ k b) := by
  obtain ⟨hj,hj'⟩ := D.fine_input hi
  have hh' ω (hw : D.retains α H V s ω) := (D.repin ω).before_contact ha (hh _ hw) hi
  obtain ⟨hf,hi'⟩ := D.flip_match hi (serial_bound (show serial h < serial k by omega)) he
  have hlt := ho.before_next ht hj
  have hn := serial_bound hlt
  have h₁ := D.advances hn hf
  have h₂ (ω) := (D.repin ω).off_root hn b
  have h₃ := D.inside hb (tick n m (B.path j).a)
  rw [← h₁] at h₃
  obtain ⟨hp,hr⟩ := D.step_rep hjmem hj' (fun ω hw => (hh' ω hw).1)
    (fun ω => by rw [h₁]; exact h₂ ω) h₃
  rw [h₁] at hp hr
  have h₄ : serial (tick n m (B.path j).a) ≤ serial (opening B α k) := by
    rw [serial_tick hn]; exact hlt
  have hz (ω) (hw : D.retains α H V s ω) : (D.repin ω).active (opening B α k) b ∧
      (D.repin ω).reading δ (opening B α k) b =
        (D.repin ω).reading δ (tick n m (B.path j).a) b := by
    refine (D.repin ω).flight h₄ hb (hp ω hw) ?_
    intro u hl hu j' hv
    rw [serial_tick hn] at hl
    have ht' : u = (B.path j').a := (B.input_iff.mp hv).1
    have h₅ : serial (opening B α h) ≤ serial (B.path j).a := by
      rw [← hj]; exact opens_before _ _ (gate_stamp B α j).symm rfl
    have h₆ := ho.catches (j := j') ht (by rw [← ht']; omega) (ht' ▸ hu)
    exact D.only hi' (by rw [ht',gate_stamp B α j,gate_stamp B α j',hj,h₆]) (by omega) j' hv
  exact ⟨fun ω hw => (hz _ hw).1,hr.rewrite fun ω hw =>
    congrArg₂ (· - ·) (hh' ω hw).2 (hz ω hw).2.symm⟩

theorem skip_rep (ho : Ordered B α) (ht : serial h + 1 = serial k)
    (ha : valid (B := B) δ a) (hh : D.present α H V s h a)
    (hi : ∀ j, ¬InputOf (D.board α) j (h,a)) (he : ((D.board α).run D.c (h,a)).2 = b) :
    D.present α H V s k b ∧ D.family α H V s 0 (D.station α δ h a) (D.station α δ k b) := by
  rw [← D.untouched hi (serial_bound (show serial h < serial k by omega)) he]
  have hz (ω) (hw : D.retains α H V s ω) : (D.repin ω).readyAt α k a ∧
      (D.repin ω).potential α δ k a = (D.repin ω).potential α δ h a := by
    refine (D.repin ω).flight (ho.rising (show serial h < serial k by omega)).le ha (hh ω hw) ?_
    intro u hl hu j hj
    have hu' : u = (B.path j).a := (B.input_iff.mp hj).1
    rw [hu'] at hl hu
    exact hi j (D.board_input hj (ho.catches ht hl hu))
  exact ⟨fun ω hw => (hz ω hw).1,0,Cert.Box.zero _ _,fun ω hw => by
    simp only [station,(hz ω hw).2,sub_self,Pi.zero_apply,zero_mul,sum_const_zero]⟩

end Signal
end Mott.Wind
