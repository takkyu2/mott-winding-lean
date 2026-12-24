module

public import Mott.Extent

/-! # A single spatial branching factor and exponential comparisons -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter
open BoxGrid
namespace Atlas

variable {b g u z H N M : ℕ} {σ : ℝ} {ℓ : Layout H}

theorem below_binary (u : ℕ) : u ≤ 2^u := (Nat.lt_two_pow_self).le

theorem poly_binary (z : ℕ) {e : ℕ} (he : e ≤ z) :
    z^e ≤ 2^(z^2) := by
  refine (Nat.pow_le_pow_left (below_binary z) e).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ he)

theorem poly_at_height {e a : ℕ} (hz : 0 < z) (he : e ≤ z) (ha : 2 ≤ a) :
    z^e ≤ 2^(z^a) :=
  (poly_binary z he).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right hz ha))

theorem scaled_height {a d c : ℕ} (hz : 0 < z) (he : c ≤ z) (ha : d < a) :
    c*z^d ≤ z^a := by
  refine le_trans ?_ (Nat.pow_le_pow_right hz ha)
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ he

structure Radix (b g : ℕ) (σ : ℝ) : Prop where
  binary : b = 2^g
  size : 4096 ≤ g
  wide : 1024 ≤ b
  regime : Regime b σ
  growth : 2 ≤ σ
  spatial : 8 ≤ σ^2
  lower : b ≤ (2:ℝ)^16*σ^2

theorem radix_exists : ∃ b g σ, Radix b g σ := by
  have make (v : ℕ) (hv : 2048 ≤ v) : Radix (2^(2*v)) (2*v) ((2:ℝ)^(v-8)) := by
    have hg : 1024 ≤ 2^(2*v) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ 2*v by omega)
    have hp : (4:ℝ) ≤ 2^(v-8) := by
      rw [show (4:ℝ) = 2^2 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have he : (↑(2^(2*v):ℕ):ℝ) = 2^16 * ((2:ℝ)^(v-8))^2 := by
      rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add,show 16+(v-8)*2 = 2*v by omega]
    refine ⟨rfl,by omega,hg,⟨by omega,by positivity,?_⟩,by linarith,?_,he.le⟩
    · rw [mul_pow,he]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact le_trans (by norm_num : (8:ℝ) ≤ 4^2) (pow_le_pow_left₀ (by norm_num) hp _)
  exact ⟨_,_,_,make 2048 le_rfl⟩

namespace Radix
variable (h : Radix b g σ)
include h

theorem base : 1 < b := lt_of_lt_of_le (by decide) h.wide

theorem large : 0 < g := lt_of_lt_of_le (by decide) h.size

theorem exp (u : ℕ) : b^u = 2^(g*u) := by rw [h.binary,pow_mul]

theorem charge (u : ℕ) {a d : ℕ} (hs : 18*a + g*d ≤ g*a) :
    (4:ℝ)^(a*u) * ↑((b^u)^d:ℕ) ≤ (σ^(a*u))^2 := by
  have hb : (b:ℝ)^(a*u) ≤ ((2:ℝ)^16*σ^2)^(a*u) :=
    pow_le_pow_left₀ (by positivity) h.lower _
  rw [mul_pow,← pow_mul,← pow_mul σ,mul_comm 2,pow_mul σ] at hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(16*(a*u)))
  refine le_trans ?_ hb
  rw [h.binary,show (4:ℝ) = 2^2 by norm_num]
  push_cast
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  linarith only [Nat.mul_le_mul_right u hs]

end Radix
end Atlas
end Mott
