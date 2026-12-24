module

public import Winding.ChainBound

/-! # Keeping a full top-scale neighbourhood in the overlap -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}


def stride (ℓ : Layout H) := ℓ.b^ℓ.d / 4
def stepSize (ℓ : Layout H) := H*stride ℓ
def chartCount (b : ℕ) := 48*b
def slots (ℓ : Layout H) := 2^(2*ℓ.n+8)
def spaceOut (ℓ : Layout H) := ℓ.b^(2*ℓ.n+8)

theorem slots_eq (ℓ : Layout H) : slots ℓ = 256*ℓ.capacity*ℓ.capacity := by
  unfold slots Layout.capacity
  rw [pow_add,Nat.mul_comm 2 ℓ.n,pow_mul,sq]
  ring

theorem length_le (h : Climb ℓ g u z L) : ℓ.n ≤ 210*z := by
  rw [h.depth,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((below_binary _).trans_eq h.binary.symm)

theorem length_ge (h : Climb ℓ g u z L) : 16 ≤ ℓ.n := by
  rw [h.depth]
  exact le_trans (by have := h.radix.size; omega : 16 ≤ 210*g)
    (Nat.le_mul_of_pos_right _ h.start)

theorem reach_exp (h : Climb ℓ g u z L) : g*(ℓ.n*ℓ.n+ℓ.n+6)+z ≤ z^208 := by
  have ht := h.ten
  have hp := h.pos
  have hg : g ≤ z := by have := h.floor; omega
  have hn : ℓ.n ≤ z^2 := (length_le h).trans (by rw [sq]; gcongr; omega)
  have hh : ℓ.n+6 ≤ 2*z^2 := by
    have he := Nat.le_self_pow (by decide : 2 ≠ 0) z
    omega
  have hf : ℓ.n*ℓ.n+ℓ.n+6 ≤ 3*z^4 := by
    have hu := Nat.mul_le_mul hn hn
    rw [← pow_add,show 2+2 = 4 by rfl] at hu
    have := Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)
    omega
  have he := Nat.mul_le_mul hg hf
  rw [Nat.mul_left_comm z 3,← pow_succ',show 4+1 = 5 by rfl] at he
  have hs := Nat.le_self_pow (by decide : 5 ≠ 0) z
  refine le_trans (b := z^6) ?_ (Nat.pow_le_pow_right hp (by decide))
  rw [pow_succ']
  have := Nat.mul_le_mul_right (z^5) (by omega : 4 ≤ z)
  omega

theorem reach_small (h : Climb ℓ g u z L) :
    65536 * reach ℓ.b ℓ.n ≤ ℓ.b^ℓ.d := by
  have hb := h.radix.wide
  have hh := ℓ.width
  have he : 6*ℓ.b * (H*(65536*reach ℓ.b ℓ.n)) ≤ L := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by decide : 0 < 2) (reach_exp h)).trans h.low)
    rw [pow_add,pow_mul,← h.radix.binary]
    have hp : H ≤ 2^z := h.side.trans (below_binary _)
    rw [pow_add]
    have hi : 6*ℓ.b*65536 ≤ ℓ.b^6 := by
      rw [pow_succ, Nat.mul_right_comm]
      exact Nat.mul_le_mul_right ℓ.b (le_trans (by decide) (Nat.pow_le_pow_left hb 5))
    unfold reach
    calc
      _ = (ℓ.b^(ℓ.n*ℓ.n+ℓ.n) * (6*ℓ.b*65536)) * H := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hp
  have hh' := le_of_mul_le_mul_left (he.trans h.wide) (by positivity : 0 < 6*ℓ.b)
  exact le_of_mul_le_mul_left hh' hh

theorem overlap_room (h : Climb ℓ g u z L) :
    16384 * reach ℓ.b ℓ.n ≤ stride ℓ := by
  have := reach_small h
  unfold stride; omega

theorem overlap_slots (h : Climb ℓ g u z L) :
    slots ℓ * spaceOut ℓ ≤ stride ℓ := by
  have hb := ℓ.scale.wide
  have hs : slots ℓ ≤ spaceOut ℓ := Nat.pow_le_pow_left (by omega) _
  refine (Nat.mul_le_mul_right _ hs).trans (le_trans ?_ (overlap_room h))
  refine le_trans ?_ (Nat.le_mul_of_pos_left (reach ℓ.b ℓ.n) (by decide : 0 < 16384))
  unfold spaceOut reach
  rw [← pow_add]
  apply Nat.pow_le_pow_right ℓ.base_pos
  have hh := length_ge h
  have := Nat.mul_le_mul_right ℓ.n hh
  omega

theorem step_fits (h : Climb ℓ g u z L) :
    4*stepSize ℓ ≤ ℓ.sideAt ℓ.d ∧ ℓ.sideAt ℓ.d ≤ 8*stepSize ℓ := by
  have hp := reach_pos ℓ.base_pos ℓ.n
  have ht := overlap_room h
  unfold stepSize Layout.sideAt
  rw [Nat.mul_left_comm,Nat.mul_left_comm 8]
  unfold stride at *
  exact ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega)⟩

theorem charts_cover (h : Climb ℓ g u z L) :
    L ≤ chartCount ℓ.b * stepSize ℓ :=
  h.wide.trans ((Nat.mul_le_mul_left _ (step_fits h).2).trans_eq (by unfold chartCount; ring))

end Mott.Wind
