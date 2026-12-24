module

public import Winding.Selected

/-! # Growing ranges for the geometric test, with summable reciprocal ratios -/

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


def reach (b k : ℕ) := b^(k*k+k)

theorem reach_pos (hb : 0 < b) (k : ℕ) : 0 < reach b k := pow_pos hb _

@[simp] theorem reach_zero (b : ℕ) : reach b 0 = 1 := by simp [reach]

theorem reach_succ (b k : ℕ) : reach b (k+1) = reach b k * b^(2*k+2) := by
  unfold reach
  rw [← pow_add]
  congr 1
  ring

theorem reach_ratio (hb : 2 ≤ b) (k : ℕ) : b^2*2^k*reach b k ≤ reach b (k+1) := by
  rw [reach_succ,mul_comm _ (reach b k)]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb k)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem reach_ratio' (hb : 2 ≤ b) (k : ℕ) : 2*reach b k ≤ reach b (k+1) := by
  refine le_trans ?_ (reach_ratio hb k)
  exact Nat.mul_le_mul_right _ ((hb.trans (Nat.le_self_pow (by decide) _)).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

theorem reach_mono (hb : 2 ≤ b) : Monotone (reach b) :=
  monotone_nat_of_le_succ (fun k => by have := reach_ratio' hb k; omega)

theorem reach_lower (hb : 0 < b) (k : ℕ) : b^k ≤ reach b k :=
  Nat.pow_le_pow_right hb (Nat.le_add_left _ _)

theorem same_tile_near (hb : 0 < b) (h : parent b x = parent b y) : Near b x y := by
  have hx := cube_mem.mp (show x ∈ cube (fun i => parent b x i*b) b from
    (mem_tiles hb).mpr rfl)
  have hy := cube_mem.mp (show y ∈ cube (fun i => parent b x i*b) b from
    (mem_tiles hb).mpr h.symm)
  intro i
  have := hx i
  have := hy i
  omega

theorem scale_separate (hb : 0 < b) (hk : k ≤ n) (hx : Near (2*reach b n) X x)
    (hy : Near (2*reach b n) Y y) (hs : ¬Near (5*reach b n) X Y) :
    parent (b^k) x ≠ parent (b^k) y := by
  intro he
  have hr := (Nat.pow_le_pow_right hb hk).trans (reach_lower hb n)
  exact hs ((hx.trans ((same_tile_near (pow_pos hb _) he).trans hy.symm)).mono (by omega))

def countExp : ℕ → ℕ
  | 0 => 0
  | k+1 => 6*((k+1)*(k+1)+(k+1)+1) + 2*countExp k

theorem count_exact (k : ℕ) :
    countExp k + (6*k*k+30*k+54) = 54*2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [countExp,pow_succ,← Nat.mul_assoc,← ih]
    ring

theorem ball_size (hb : 3 ≤ b) (k : ℕ) (X : Point) :
    (ball (reach b k) X).card ≤ (b^(k*k+k+1))^3 := by
  refine (ball_card _ _).trans (Nat.pow_le_pow_left ?_ _)
  rw [pow_succ]
  have hp := reach_pos (by omega : 0 < b) k
  have he := Nat.mul_le_mul_left (reach b k) hb
  unfold reach at *
  omega

end Mott.Wind
