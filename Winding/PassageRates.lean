module

public import Winding.FirstExit

/-! # Summable losses of the dual passage estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
variable {d n : ℕ} {G : Point → Prop}

def extent (H d k : ℕ) := H * reach d k
def radius (H d k : ℕ) := extent H d k / 2
def slack (H d : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 64*(extent H d k : ℝ)

def slope (k : ℕ) : ℝ := 2 - 1/(2:ℝ)^k

theorem extent_base (hd : 2 ≤ d) (H k : ℕ) : H ≤ extent H d k :=
  Nat.le_mul_of_pos_right _ (reach_pos (by omega) _)

theorem extent_mono (hd : 2 ≤ d) (H : ℕ) : Monotone (extent H d) :=
  fun _ _ h => Nat.mul_le_mul_left _ (reach_mono hd h)

theorem extent_grow (hd : 1024 ≤ d) (H k : ℕ) :
    1024 * 2^k * extent H d k ≤ extent H d (k+1) := by
  have hd' : 1024 ≤ d^2 := hd.trans (Nat.le_self_pow (by decide) d)
  unfold extent
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd')).trans
    (reach_ratio (by omega) _))

theorem extent_gap (hd : 1024 ≤ d) (H k : ℕ) :
    1024 * extent H d k ≤ extent H d (k+1) :=
  le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))) (extent_grow hd H k)

theorem room (hd : 1024 ≤ d) (H k : ℕ) :
    radius H d (k+1) + H ≤ extent H d (k+1) := by
  have hx := extent_gap hd H k
  have hy := extent_base (by omega : 2 ≤ d) H k
  unfold radius; omega

theorem slope_pos (k : ℕ) : 1 ≤ slope k := by
  have hh : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  unfold slope
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hh]

theorem slope_le (k : ℕ) : slope k ≤ 2 := sub_le_self _ (by positivity)
theorem slope_next (k : ℕ) : slope k + 1/2^(k+1) = slope (k+1) := by
  unfold slope
  rw [pow_succ]
  field_simp
  ring

theorem slack_nonneg (H d k : ℕ) : 0 ≤ slack H d k := by
  cases k <;> rw [slack]
  positivity

theorem slack_bound (hd : 1024 ≤ d) (H k : ℕ) :
    slack H d k ≤ (extent H d k:ℝ) := by
  cases k with
  | zero => rw [slack]; positivity
  | succ k =>
    rw [slack]
    have ht : 64 * extent H d k ≤ extent H d (k+1) :=
      (Nat.mul_le_mul_right _ (by decide : 64 ≤ 1024)).trans (extent_gap hd H k)
    exact_mod_cast ht

theorem rate_step (hd : 1024 ≤ d) (H k : ℕ) :
    (slope k + 1/2^(k+1))*slack H d (k+1) ≤ 1/2^(k+1)*radius H d (k+1) := by
  rw [slope_next]
  refine (mul_le_mul_of_nonneg_right (slope_le _) (slack_nonneg _ _ _)).trans ?_
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),slack,pow_succ]
  have hn : 256 * 2^k * extent H d k ≤ radius H d (k+1) := by
    have hi := extent_grow hd H k
    rw [Nat.mul_assoc] at hi ⊢
    unfold radius
    omega
  have hr : (256:ℝ) * 2^k * extent H d k ≤ radius H d (k+1) := by exact_mod_cast hn
  linarith only [hr]

end Passage
end Mott.Wind
