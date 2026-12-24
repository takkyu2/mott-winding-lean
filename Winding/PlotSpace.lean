module

public import Winding.OverlapSize
public import Winding.PlotRisk

/-! # Spatial room to add a whole new group of defect witnesses -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V W : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}

theorem higher_exp (h : Climb ℓ g u z L) : g*((2*ℓ.n)*(2*ℓ.n)+(2*ℓ.n)+6)+z ≤ z^208 := by
  have ht := h.ten
  have hp := h.pos
  have hg : g ≤ z := by have := h.floor; omega
  have hn : (2*ℓ.n) ≤ z^2 := by
    have hw := length_le h
    have hr := Nat.mul_le_mul_right z (show 420 ≤ z by omega)
    rw [sq]; omega
  have hh : (2*ℓ.n)+6 ≤ 2*z^2 := by
    have he := Nat.le_self_pow (by decide : 2 ≠ 0) z
    omega
  have hf : (2*ℓ.n)*(2*ℓ.n)+(2*ℓ.n)+6 ≤ 3*z^4 := by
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

theorem higher_small (h : Climb ℓ g u z L) :
    65536 * reach ℓ.b (2*ℓ.n) ≤ ℓ.b^ℓ.d := by
  have hb := h.radix.wide
  have hh := ℓ.width
  have he : 6*ℓ.b * (H*(65536*reach ℓ.b (2*ℓ.n))) ≤ L := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by decide : 0 < 2) (higher_exp h)).trans h.low)
    rw [pow_add,pow_mul,← h.radix.binary]
    have hp : H ≤ 2^z := h.side.trans (below_binary _)
    rw [pow_add]
    have hi : 6*ℓ.b*65536 ≤ ℓ.b^6 := by
      rw [pow_succ, Nat.mul_right_comm]
      exact Nat.mul_le_mul_right ℓ.b (le_trans (by decide) (Nat.pow_le_pow_left hb 5))
    unfold reach
    calc
      _ = (ℓ.b^((2*ℓ.n)*(2*ℓ.n)+(2*ℓ.n)) * (6*ℓ.b*65536)) * H := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hp
  have hh' := le_of_mul_le_mul_left (he.trans h.wide) (by positivity : 0 < 6*ℓ.b)
  exact le_of_mul_le_mul_left hh' hh


def exclude (b n : ℕ) (U : Finset Point) := U.biUnion (ball (5*reach b n))

def density (b k : ℕ) : ℝ := ((b:ℝ)^(24*(k+1)))⁻¹

theorem density_pos (hb : 0 < b) (k : ℕ) : 0 < density b k := by unfold density; positivity

theorem exclude_bound (hb : 1024 ≤ b) (hu : U.card ≤ 2^n) :
    (exclude b n U).card ≤ b^(n+3*(n*n+n+1)) := by
  have hp := reach_pos (by omega : 0 < b) n
  have he (X) : (ball (5*reach b n) X).card ≤ b^(3*(n*n+n+1)) := by
    rw [Nat.mul_comm 3,pow_mul,pow_succ b (n*n+n)]
    apply (ball_card _ _).trans
    refine Nat.pow_le_pow_left ?_ _
    have hh := Nat.mul_le_mul_left (reach b n) hb
    unfold reach at *
    omega
  refine card_biUnion_le.trans ((sum_le_sum (fun X _ => he X)).trans ?_)
  rw [sum_const,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ (hu.trans (Nat.pow_le_pow_left (by omega) _))

theorem exclude_paid (h : Climb ℓ g u z L) (hk : k ≤ ℓ.n) (hu : U.card ≤ ℓ.capacity) :
    ((exclude ℓ.b ℓ.n U).card : ℝ) ≤ ℓ.blocks.card * density ℓ.b k := by
  have hb := h.radix.wide
  have hh := length_ge h
  have hp : reach ℓ.b (2*ℓ.n) ≤ ℓ.b^ℓ.d := by have := higher_small h; omega
  rw [density,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he : (exclude ℓ.b ℓ.n U).card * ℓ.b^(24*(k+1)) ≤ ℓ.blocks.card := by
    rw [Layout.blocks,tiles_card]
    refine (Nat.mul_le_mul_right _ (exclude_bound hb hu)).trans ?_
    rw [← pow_add]
    refine (le_trans ?_ (Nat.pow_le_pow_left hp 3))
    unfold reach
    rw [← pow_mul]
    apply Nat.pow_le_pow_right ℓ.base_pos
    nlinarith
  exact_mod_cast he

end Mott.Wind.Plots
