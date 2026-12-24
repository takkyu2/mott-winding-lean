module

public import Winding.LineField

/-! # Changing the route at a recorded switch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Lines
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal
variable {D D' : Signal B}
variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}

def recorded (D : Signal B) (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L)
    (U : Finset (Port p n m)) := D.wire ∩ D.key α H V s ⊆ U

omit [NeZero L] in
theorem recorded.self (D : Signal B) (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :
    recorded D α H V s D.wire := inter_subset_left

omit [NeZero L] in
theorem recorded.start (G : recorded D α H V s U)
    (ha : D.reliable α H V δ s a) (hh : D.active (0,0) a) :
    markPort D.π (0,0) a ∈ U := by
  obtain ⟨⟨t,ht,_,rfl,hd⟩,hc⟩ := ha
  exact G (mem_inter.mpr ⟨hh,mem_union_left _ (mem_image.mpr ⟨t,mem_filter.mpr
    ⟨mem_univ _,ht,hd,hc⟩,by rw [mark_zero]; rfl⟩)⟩)

theorem Meter.pass (E : Meter B D.π U W δ (D.links α H V s) ρ)
    (G : recorded D α H V s U)
    (ho : Ordered B α) (ht : serial h + 1 = serial k)
    (ha : valid (B := B) δ a) (hb : valid (B := B) δ b) (hd : D.readyAt α h a)
    (hh : markPort D.π (opening B α h) a ∈ U)
    (hjmem : j ∈ D.links α H V s) (hi : InputOf (D.board α) j (h,a))
    (he : ((D.board α).run D.c (h,a)).2 = b) :
    D.readyAt α k b ∧ markPort D.π (opening B α k) b ∈ U ∧
    |desk B D.π W α h a - desk B D.π W α k b| ≤ ρ := by
  obtain ⟨hj,hj'⟩ := D.fine_input hi
  have hh' := E.before ha hh hi
  obtain ⟨hf,hi'⟩ := D.flip_match hi (serial_bound (show serial h < serial k by omega)) he
  have hlt := ho.before_next ht hj
  have hn := serial_bound hlt
  have h₁ := D.advances hn hf
  have h₂ := D.forward (D.before_contact ha hd hi).1
  have h₃ := G (mem_inter.mpr ⟨h₂,D.key_output hjmem hj'⟩)
  rw [h₁] at h₃
  have hr := E.step j hjmem _ hj' D.c b hn hf hb hh'.1 h₃
  have h₄ : serial (tick n m (B.path j).a) ≤ serial (opening B α k) := by
    rw [serial_tick hn]; exact hlt
  have hz : markPort D.π (opening B α k) b ∈ U ∧
      read D.π W (opening B α k) b = read D.π W (tick n m (B.path j).a) b := by
    refine E.flight h₄ hb h₃ ?_
    intro u hl hu j' hv
    rw [serial_tick hn] at hl
    have ht' : u = (B.path j').a := (B.input_iff.mp hv).1
    have h₅ : serial (opening B α h) ≤ serial (B.path j).a := by
      rw [← hj]; exact opens_before _ _ (gate_stamp B α j).symm rfl
    have h₆ := ho.catches (j := j') ht (by rw [← ht']; omega) (ht' ▸ hu)
    exact D.only hi' (by rw [ht',gate_stamp B α j,gate_stamp B α j',hj,h₆]) (by omega) j' hv
  refine ⟨(D.past_contact ho ht ha hb hd hi he).1,hz.1,?_⟩
  rw [← hh'.2,desk,hz.2]
  exact hr

theorem Meter.skip (E : Meter B D.π U W δ J ρ)
    (ho : Ordered B α) (ht : serial h + 1 = serial k)
    (ha : valid (B := B) δ a) (hd : D.readyAt α h a) (hh : markPort D.π (opening B α h) a ∈ U)
    (hi : ∀ j, ¬InputOf (D.board α) j (h,a)) (he : ((D.board α).run D.c (h,a)).2 = b) :
    D.readyAt α k b ∧ markPort D.π (opening B α k) b ∈ U ∧
    desk B D.π W α k b = desk B D.π W α h a := by
  refine ⟨(D.depart ho ht ha hd hi he).1,?_⟩
  rw [← D.untouched hi (serial_bound (show serial h < serial k by omega)) he]
  refine E.flight (ho.rising (show serial h < serial k by omega)).le ha hh ?_
  intro u hl hu j hj
  have hu' : u = (B.path j).a := (B.input_iff.mp hj).1
  rw [hu'] at hl hu
  exact hi j (D.board_input hj (ho.catches ht hl hu))

end Mott.Wind.Lines
