module

public import Winding.Signal

/-! # Fine-clock voltage during a flight and across a switch -/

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

namespace Signal
variable (D : Signal B)

variable {D₁ : Signal B}


theorem stay (hv : v ∈ D.wire) (hn : D.focus ≠ D.path v)
    (hs : cushioned 1 δ (B.chart.site (D.path v))) (hi : ∀ j, ¬B.Input j v) :
    D.relative δ (D.path v) = D.relative δ v := by
  have hd : ∀ a, D.net.run a v ∈ D.wire → D.net.run a v = D.net.run D.c v :=
    fun a _ => (B.contacts.built (dial D.π)).other v (fun j h => hi j (.inl h))
      (fun j h => hi j (.inr h)) a D.c
  have he := unbranched D.net (B := D.wire) (c := D.c) (e := D.focus) rfl D.neutral hv hd
  rw [D.balance hn hs]
  exact congrArg (fun r => r - gauge D.axis δ (B.chart.dest v)) he

theorem change (hv : v ∈ D.wire) (hn : D.focus ≠ D.path v)
    (hs : cushioned 1 δ (B.chart.site (D.path v))) (hi : B.Input j v) :
    (D.relative δ v - D.relative δ (D.path v))^2 ≤ D.drop j := by
  rw [D.balance hn hs,relative,sub_sub_sub_cancel_right]
  exact gate_change D.net (B.contacts.built _) (c := D.c) rfl D.neutral hv hi

omit [NeZero L] in
theorem gap (hv : v ∈ D.wire) (hw : w ∈ D.wire)
    (hi : B.Input j v) (hi' : B.Input j w) (δ : Site L) :
    (D.relative δ v - D.relative δ w)^2 ≤ 2*D.drop j := by
  have he : B.chart.dest v = B.chart.dest w :=
    (B.launch_dest j (B.input_iff.mp hi).1 (B.input_iff.mp hi).2).trans
      (B.launch_dest j (B.input_iff.mp hi').1 (B.input_iff.mp hi').2).symm
  rw [relative,relative,he,sub_sub_sub_cancel_right]
  rcases hi with rfl|rfl <;> rcases hi' with rfl|rfl
  · rw [sub_self]; exact le_trans (by norm_num) (mul_nonneg zero_le_two (D.drop_pos j))
  · exact (switch_gap D.net (i := j) hv hw D.focus D.charge).le
  · rw [sub_sq_comm]
    exact (switch_gap D.net (i := j) hw hv D.focus D.charge).le
  rw [sub_self]; exact le_trans (by norm_num) (mul_nonneg zero_le_two (D.drop_pos j))

def valid (δ : Site L) (a : Fin p) := ∃ s, B.Regular s ∧ cushioned 2 δ s ∧ a = B.name s

omit [Fintype τ] [DecidableEq τ] in
theorem inside (ha : valid (B := B) δ a) (l : Stamp n m) :
    cushioned 1 δ (B.chart.site (markPort D.π l a)) := by
  obtain ⟨s,hs,ht,rfl⟩ := ha
  exact ht.move (D.close hs l)

omit [NeZero L] [Fintype τ] in
theorem advances (ht : l ≠ terminal n m) (he : B.contacts.flip D.c v = markPort D.π l b) :
    D.path v = markPort D.π (tick n m l) b := by
  rw [path,net,Contacts.circuit_run,Contacts.change_dial,Perm.mul_apply,Pairs.swapSet_apply,
    he,mark_step,ite_eq_right ht,Perm.one_apply]

omit [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem off_root (ht : l ≠ terminal n m) (a : Fin p) :
    D.focus ≠ markPort D.π (tick n m l) a := by
  intro hh
  have he : (0,0) = tick n m l := congrArg Prod.fst hh
  have hi := congrArg serial he
  rw [serial_tick ht,serial_zero] at hi
  omega

def active (l : Stamp n m) (a : Fin p) := markPort D.π l a ∈ D.wire
def reading (δ : Site L) (l : Stamp n m) (a : Fin p) := D.relative δ (markPort D.π l a)

theorem flight (ht : serial l ≤ serial l') (ha : valid (B := B) δ a)
    (hh : D.active l a)
    (hf : ∀ u, serial l ≤ serial u → serial u < serial l' → ∀ j,
      ¬B.Input j (markPort D.π u a)) :
    D.active l' a ∧ D.reading δ l' a = D.reading δ l a := by
  refine interval_induction (A := fun u => D.active u a ∧ D.reading δ u a = D.reading δ l a)
    ht ⟨hh,rfl⟩ ?_
  intro u hl hu ih
  have hi := hf u hl hu
  have ht' := serial_bound hu
  have hflip := B.contacts.flip_other D.c (markPort D.π u a)
    (fun j h => hi j (.inl h)) (fun j h => hi j (.inr h))
  have he := D.advances ht' hflip
  have hn := D.off_root ht' a
  have hs := D.inside ha (tick n m u)
  rw [← he] at hn hs
  exact ⟨by rw [active,← he]; exact D.forward ih.1,
    (show D.reading δ (tick n m u) a = D.reading δ u a by
      rw [reading,← he,D.stay ih.1 hn hs hi]; rfl).trans ih.2⟩

end Signal
end Mott.Wind
