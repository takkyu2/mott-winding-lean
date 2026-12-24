module

public import Winding.Potential

/-! # The chronological embedding of switch layers in the original film -/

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


omit [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem serial_lt (h : l.1 < l'.1) : serial l < serial l' :=
  lt_of_not_ge (fun he => (not_le_of_gt h) (layer_le_of_serial he))

def Ordered (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) :=
  StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i)))

def opening (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (t : Stamp N M) : Stamp n m :=
  (B.cal.layer (α t),0)

def moment (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (j : B.Mark) :=
  α.symm (B.trial j)

omit [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem gate_stamp (B : Book τ L K n m p d) (α : Stamp N M ≃ τ) (j : B.Mark) :
    (B.path j).a.1 = (opening B α (moment B α j)).1 := by
  rw [moment,opening,apply_symm_apply]
  rfl

omit [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem opens_before (l l' : Stamp n m) (ht : l.1 = l'.1) (hi : l.2 = 0) :
    serial l ≤ serial l' := by
  rw [serial_val,serial_val,ht,hi]
  simp

namespace Ordered
variable (ho : Ordered B α)
include ho

omit [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem layer (ht : serial h < serial k) :
    (opening B α h).1 < (opening B α k).1 := by
  have he := ho (show finProdFinEquiv h < finProdFinEquiv k from ht)
  simp only [symm_apply_apply] at he
  exact he

omit [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem rising (ht : serial h < serial k) :
    serial (opening B α h) < serial (opening B α k) := serial_lt (ho.layer ht)

omit [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem later (ht : serial (B.path j).a < serial (opening B α h)) :
    serial (moment B α j) < serial h := by
  by_contra! he
  apply not_le_of_gt ht
  have hl := opens_before (opening B α (moment B α j)) (B.path j).a
    (gate_stamp _ _ _).symm rfl
  rcases eq_or_lt_of_le he with hh|hh
  · rwa [serial_injective hh]
  exact (ho.rising hh).le.trans hl

omit [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem catches (ht : serial h + 1 = serial k)
    (hl : serial (opening B α h) ≤ serial (B.path j).a)
    (hu : serial (B.path j).a < serial (opening B α k)) : moment B α j = h := by
  have hi := ho.later hu
  have he : serial h ≤ serial (moment B α j) := by
    by_contra! hh
    have hs := ho.layer hh
    rw [← gate_stamp] at hs
    exact not_lt_of_ge (layer_le_of_serial hl) hs
  exact serial_injective (by omega)

omit [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem before_next (ht : serial h + 1 = serial k) (hj : moment B α j = h) :
    serial (B.path j).a < serial (opening B α k) := by
  apply serial_lt
  rw [gate_stamp B α,hj]
  exact ho.layer (by omega)

end Ordered

end Mott.Wind
