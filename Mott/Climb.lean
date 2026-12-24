module

public import Mott.Brackets

/-! # Spatial scales, with all volume-independent constants absorbed below z -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter
open BoxGrid
namespace Atlas

variable {b g u z H N M : ℕ} {σ : ℝ} {ℓ : Layout H}
variable {q D ε r : ℝ}

def coverCost (b : ℕ) := (6*(b:ℝ))^3

theorem coverCost_pos (hb : 0 < b) : 0 < coverCost b := by unfold coverCost; positivity

structure Climb (ℓ : Layout H) (g u z L : ℕ) : Prop where
  radix : Radix ℓ.b g ℓ.σ
  start : 1 ≤ u
  level : z = ℓ.b^u
  depth : ℓ.n = (210*g)*u
  low : 2^(z^208) ≤ L
  high : L^12 ≤ 2^(z^210)
  floor : 10000+1000*g ≤ z
  middle : 2000*g ≤ 2^u
  frame : 40000*H ≤ z
  single : 2*H^3 ≤ 2^u
  pad : 33*ℓ.B ≤ H
  short : 6*ℓ.sideAt ℓ.d ≤ L
  wide : L ≤ 6*ℓ.b * ℓ.sideAt ℓ.d
  cover : coverCost ℓ.b ≤ z

structure ClimbExtra (ℓ : Layout H) (N M z : ℕ) (D ε r : ℝ) : Prop where
  fee : 0 < D
  cost : D ≤ z
  rows : N+1 ≤ z
  slots : M+1 ≤ z
  travel : ℓ.cost ≤ z
  rate : 0 < r
  bound : r ≤ 1
  back : 1/(z:ℝ) ≤ r
  grant : 0 < ε
  tiny : ε ≤ 1/1024
  tests : (ℓ.b:ℝ)^6*ε ≤ 1/2
  tail : 1/(z:ℝ) ≤ ε^15
  weight : Real.exp 6 ≤ z
  hops : hopCost+1 ≤ z

namespace Climb
variable (h : Climb ℓ g u z L)
include h

theorem ten : 10000 ≤ z := by have := h.floor; omega
theorem pos : 0 < z := by have := h.ten; omega
theorem large : (10000:ℝ) ≤ z := by exact_mod_cast h.ten
theorem realpos : 0 < (z:ℝ) := Nat.cast_pos.mpr h.pos
theorem one : (1:ℝ) ≤ z := by linarith only [h.large]
theorem side : H ≤ z := by have := h.frame; omega
theorem origin : (1:ℝ) ≤ L := by
  exact_mod_cast (le_trans (by positivity : 0 < 2^(z^208)) h.low : 1 ≤ L)
theorem mass : ((L^3:ℕ):ℝ) ≤ coverCost ℓ.b * ℓ.space := by
  rw [Layout.space,coverCost,← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left h.wide 3
theorem binary : z = 2^(g*u) := h.level.trans (h.radix.exp u)
theorem power (e : ℕ) : ℓ.b^(e*u) = z^e := by
  rw [h.level,Nat.mul_comm,pow_mul]
theorem cap : ℓ.capacity = z^210 := by
  rw [Layout.capacity,h.depth,h.binary,← pow_mul]
  congr 1; ring
theorem reserve : ℓ.b^ℓ.n = z^(210*g) := by rw [h.depth,h.power]
theorem extent (e : ℕ) : ℓ.sideAt (e*u) = H*z^e := by rw [Layout.sideAt,h.power]

theorem polynomial {e a : ℕ} (he : e ≤ 10000+1000*g) (ha : 2 ≤ a) :
    (z:ℝ)^e ≤ 2^(z^a) := by exact_mod_cast poly_at_height h.pos (he.trans h.floor) ha

theorem subvolume {e : ℕ} (he : e ≤ 10000+1000*g) :
    (z:ℝ)^e ≤ L := (h.polynomial he (by decide : 2 ≤ 208)).trans (by exact_mod_cast h.low)

theorem ratio : (z:ℝ) ≤ L := by
  simpa only [pow_one] using h.subvolume (show 1 ≤ 10000+1000*g by omega)

theorem cutoff : 212*u ≤ ℓ.d := by
  have := h.radix.size
  refine le_trans ?_ ℓ.height
  rw [h.depth]
  exact Nat.mul_le_mul_right _ (by omega)

theorem small_depth : 204*u ≤ ℓ.n := by
  have := h.radix.size
  rw [h.depth]
  exact Nat.mul_le_mul_right _ (by omega)

theorem index_count : (Fintype.card (ℓ.Index (212*u)):ℝ) * (ℓ.sideAt (212*u):ℝ)^3 =
    ℓ.space := by
  have he := h.cutoff
  unfold Layout.Index
  rw [site_card,Nat.cast_pow,← mul_pow,← Nat.cast_mul,Layout.space,Layout.sideAt,Layout.sideAt,
    Nat.mul_left_comm,← pow_add,Nat.sub_add_cancel he]

theorem volume : ℓ.space ≤ (L:ℝ)^3 := by
  apply pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr _) 3
  have := h.short; omega

end Climb
end Atlas
end Mott
