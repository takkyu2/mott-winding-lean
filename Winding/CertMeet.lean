module

public import Winding.CertVolts

/-! # Fixed coefficients for two inputs and for a meeting in the compressed window -/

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


omit [NeZero L] in
theorem both_gap (j : B.Mark) (ω : Test B) (hl : D.net.left j ∈ (D.repin ω).wire)
    (hr : D.net.right j ∈ (D.repin ω).wire) (δ : Site L) :
    D.volts δ (D.net.left j) ω - D.volts δ (D.net.right j) ω = 2 * D.currents ω j := by
  have hi : B.Input j (D.net.left j) := Or.inl rfl
  have hi' : B.Input j (D.net.right j) := Or.inr rfl
  have he : B.chart.dest (D.net.left j) = B.chart.dest (D.net.right j) :=
    (B.launch_dest j (B.input_iff.mp hi).1 (B.input_iff.mp hi).2).trans
      (B.launch_dest j (B.input_iff.mp hi').1 (B.input_iff.mp hi').2).symm
  rw [volts,volts,relative,relative,he,sub_sub_sub_cancel_right,currents,Probe.voltageGap,
    Probe.extend,ite_eq_left ((Probe.mem_gates _).mpr ⟨hl,hr⟩),Probe.rooted,Probe.gap]
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

omit [NeZero L] in
theorem pair_rep (hj : j ∈ D.links α H V s) (hi : B.Input j v) (hi' : B.Input j w)
    (hv : ∀ ω, D.retains α H V s ω → v ∈ (D.repin ω).wire)
    (hw : ∀ ω, D.retains α H V s ω → w ∈ (D.repin ω).wire) (δ : Site L) :
    D.family α H V s 2 (D.volts δ v) (D.volts δ w) := by
  rcases hi with rfl|rfl <;> rcases hi' with rfl|rfl
  · exact Cert.Rep.same ..
  · exact Cert.Rep.two_sides hj fun ω hp => D.both_gap j ω (hv _ hp) (hw _ hp) δ
  · apply Cert.Rep.symm
    exact Cert.Rep.two_sides hj fun ω hp => D.both_gap j ω (hw _ hp) (hv _ hp) δ
  exact Cert.Rep.same ..

theorem meet_rep (hj : j ∈ D.links α H V s)
    (ha : valid (B := B) δ a) (hb : valid (B := B) δ b)
    (hh : D.present α H V s h a) (hg : D.present α H V s h b)
    (hi : InputOf (D.board α) j (h,a)) (hi' : InputOf (D.board α) j (h,b)) :
    D.family α H V s 2 (D.station α δ h a) (D.station α δ h b) := by
  have hu ω (hp : D.retains α H V s ω) := (D.repin ω).before_contact ha (hh _ hp) hi
  have hv ω (hp : D.retains α H V s ω) := (D.repin ω).before_contact hb (hg _ hp) hi'
  have he := D.pair_rep hj (D.fine_input hi).2 (D.fine_input hi').2
    (fun ω hp => (hu ω hp).1) (fun ω hp => (hv ω hp).1) δ
  exact he.rewrite fun ω hp => congrArg₂ (· - ·) (hu ω hp).2 (hv ω hp).2

end Signal
end Mott.Wind
