module

public import Mott.SlotTrace

/-! # Summing the arrival permutations gives the occupation transition
Weights here use the unnormalized basis. The conjugating factors cancel in a trace. -/

@[expose] public section
noncomputable section

open Classical Finset Equiv Matrix
namespace Mott
variable {S : Type} [Fintype S] [DecidableEq S] {p : ℕ}

def forgetWire (K : LabelKernel S p) : Matrix (Occ S p) (Occ S p) ℝ :=
  Matrix.of fun u v => ∑ π, wire K u v π

theorem forgetWire_apply (K : LabelKernel S p) (u v : Occ S p) :
    forgetWire K u v = ∑ y ∈ labels v, K (place u) y := wire_sum K u v

theorem forgetWire_mul (K : LabelKernel S p) {J : LabelKernel S p} (hj : Anonymous J) :
    forgetWire (K * J) = forgetWire K * forgetWire J := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [forgetWire, of_apply, wire_mul K hj]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun τ _ => ?_
  rw [← mul_sum]
  exact congrArg (wire K u z τ * ·) (Equiv.sum_comp (Equiv.mulRight τ⁻¹) (wire J z v))

@[simp] theorem forgetWire_one (S : Type) [Fintype S] [DecidableEq S] (p : ℕ) :
    forgetWire (1 : LabelKernel S p) = 1 := by
  ext u v
  simp [forgetWire_apply, Matrix.one_apply, mem_labels]

theorem forgetWire_pow {K : LabelKernel S p} (hk : Anonymous K) (n : ℕ) :
    forgetWire (K ^ n) = forgetWire K ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, forgetWire_mul _ hk, ih, pow_succ]

theorem forgetWire_trace {K : LabelKernel S p} (hk : Anonymous K) :
    symTrace K = trace (forgetWire K) := symTrace_slot hk

theorem forgetWire_move (a b : S) (u v : Occ S p) :
    forgetWire (move p a b) u v = if Moves a b u v then (number u a : ℝ) else 0 := by
  rw [forgetWire_apply, move_sum_labels, occupation_place]

theorem forgetWire_mesh (p M n : ℕ) (h w : ℝ) (B : Matrix S S ℝ) :
    symTrace (mesh p M n h w B) = trace ((forgetWire (slice p h B (w/n)) ^ n) ^ M) := by
  rw [forgetWire_trace (mesh_anonymous _ _ _ _ _ _), mesh,
    forgetWire_pow ((slice_anonymous _ _ _ _).pow _), forgetWire_pow (slice_anonymous _ _ _ _)]

theorem forgetWire_open (p M n : ℕ) (h w : ℝ) (B : Matrix S S ℝ) (a b : S) :
    symTrace (mesh p M n h w B * move p a b) =
      trace ((forgetWire (slice p h B (w/n)) ^ n) ^ M * forgetWire (move p a b)) := by
  have hm := move_anonymous p a b
  rw [forgetWire_trace ((mesh_anonymous _ _ _ _ _ _).mul hm), forgetWire_mul _ hm, mesh,
    forgetWire_pow ((slice_anonymous _ _ _ _).pow _), forgetWire_pow (slice_anonymous _ _ _ _)]

end Mott
