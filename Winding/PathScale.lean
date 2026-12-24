module

public import Winding.PathSpan

/-! # Choosing segment lengths, neighbourhood radii and a summable loss of density -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L g u z b k n r m a l : ℕ} {ℓ : Layout H} {X Y Z x y : Point}
  {U V W : Finset Point} {I I' : Finset ℕ} {f : ℕ → Point} {A E : Point → Prop}
  {i j : ℕ} {θ : ℝ}

def chunk (b k : ℕ) := b^(4*k-3)
def separationRadius (b k : ℕ) := 1 + 2*b^k
def threshold (k : ℕ) : ℝ := 1/4 - 1/(16*2^k)

theorem plenty (h : Climb ℓ g u z L) : 32768 ≤ ℓ.b := by
  rw [h.radix.binary]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 15 ≤ g by have := h.radix.size; omega)

@[simp] theorem chunk_zero (b : ℕ) : chunk b 0 = 1 := by simp [chunk]

theorem chunk_succ (b k : ℕ) : chunk b (k+1) = b^(4*k+1) := by
  unfold chunk; congr 1

theorem chunk_pos (hb : 0 < b) (k : ℕ) : 0 < chunk b k := pow_pos hb _

theorem chunk_mono (hb : 0 < b) : Monotone (chunk b) := by
  intro k m h
  exact Nat.pow_le_pow_right hb (by omega)

theorem chunk_dvd (b k : ℕ) : chunk b k ∣ chunk b (k+1) :=
  pow_dvd_pow _ (by omega)

theorem chunk_le (hb : 0 < b) (k : ℕ) : chunk b k ≤ reach b k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [chunk_succ]
    unfold reach
    exact Nat.pow_le_pow_right hb (by cases k <;> nlinarith)

theorem radius_ok (hb : 32768 ≤ b) (k : ℕ) :
    4*chunk b (k+1)+3 ≤ reach b (k+1) := by
  have hp := chunk_pos (by omega : 0 < b) (k+1)
  have ht : chunk b (k+1)*b ≤ reach b (k+1) := by
    rw [chunk_succ,← pow_succ]
    unfold reach
    exact Nat.pow_le_pow_right (by omega) (by cases k <;> nlinarith)
  have := Nat.mul_le_mul_left (chunk b (k+1)) hb
  omega

theorem threshold_pos (k : ℕ) : 0 < threshold k := by
  have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
  rw [threshold,sub_pos,div_lt_iff₀ (by positivity)]
  linarith

theorem threshold_le (k : ℕ) : threshold k ≤ 1/4 := sub_le_self _ (by positivity)

theorem threshold_step (k : ℕ) :
    threshold (k+1) = threshold k + 1 / (32*2^k) := by
  unfold threshold
  rw [pow_succ]
  field_simp
  ring

def trimCost (b k : ℕ) := 2^k * (2*separationRadius b k+1)^3 * 2

theorem trim_paid (hb : 32768 ≤ b) (k : ℕ) :
    (trimCost b k:ℝ) ≤ 1 / (32*2^k) * chunk b (k+1) := by
  have hp : 0 < b^k := pow_pos (by omega) _
  have he : trimCost b k * (32*2^k) ≤ chunk b (k+1) := by
    unfold trimCost separationRadius
    calc
      _ ≤ 2^k * (7*b^k)^3 * 2 * (32*2^k) := by gcongr; omega
      _ = 21952*4^k*(b^k)^3 := by rw [show 4 = 2^2 by rfl,← pow_mul,Nat.mul_comm 2 k,pow_mul]; ring
      _ ≤ b*b^k*(b^k)^3 := by gcongr <;> omega
      _ = _ := by rw [chunk_succ,← pow_mul,mul_assoc b,← pow_add,← pow_succ']; congr 1; omega
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast he

end Mott.Wind.Plots
