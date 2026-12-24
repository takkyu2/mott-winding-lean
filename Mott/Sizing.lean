module

-- Adapted from mott-cycles-3d-lean: allow a larger fixed deletion budget K.

public import Mott.Moderate

/-! # Choosing finite clock parameters before the hopping ratio and the side length -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter Chime BoxGrid Atlas
namespace Schedule

variable {b g H K a R B j k₀ M C S t v : ℕ} {σ s : ℝ}
variable {z : ℕ}

set_option exponentiation.threshold 200000

def exponent (v K : ℕ) := 500000 + (3*v+3)*(tolerance K+1)

structure Sizing (b g K t v z H R B : ℕ) (σ : ℝ) : Prop where
  radix : Radix b g σ
  index : v = g*100010
  high : 100010 ≤ v
  count : 200000 + 3*v ≤ K
  long : 100000 ≤ t
  paid : 128*exponent v K ≤ t
  watch : 2^48 ≤ t
  detour : 48*(tolerance K)^2 ≤ t
  room : 54*K ≤ t
  power : z = 2^t
  floor : 2*b^6 ≤ z
  side : H = z^v
  clock : R = span t
  speed : B = 256*R
  small : 16384*(t^2)^2 + 33*B + 16388*t ≤ z
  list : ((32*B+1)^3)^K ≤ z
  cost : 2*(spatialCost b σ B (travelCost B (t^2))*K) ≤ z

theorem sizing (h : Radix b g σ) :
    ∀ᶠ t : ℕ in atTop, ∃ K v z H R B, Sizing b g K t v z H R B σ := by
  let v := g*100010
  let K := 200000+3*v
  filter_upwards [eventually_ge_atTop 100000,eventually_ge_atTop (128*exponent v K),
    eventually_ge_atTop (2^48),eventually_ge_atTop (48*(tolerance K)^2),
    eventually_ge_atTop (54*K),eventually_ge_atTop (2*b^6),local_bound,option_bound K,
    expense_bound b K σ] with t ht he hw hd hr hf hs ho hc
  exact ⟨K,v,2^t,(2^t)^v,span t,drift t,h,rfl,by unfold v; have := h.large; omega,
    le_rfl,ht,he,hw,hd,hr,rfl,hf.trans (below_binary _),rfl,rfl,rfl,hs,ho,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc⟩

namespace Sizing
variable (h : Sizing b g K t v z H R B σ)
include h

theorem time : 0 < t := lt_of_lt_of_le (by decide) h.long
theorem size : 100000 ≤ z := by rw [h.power]; exact h.long.trans (below_binary _)
theorem pos : 0 < z := lt_of_lt_of_le (by decide) h.size
theorem two : 1 < z := lt_of_lt_of_le (by decide) h.size
theorem large : (100000:ℝ) ≤ z := by exact_mod_cast h.size
theorem one : (1:ℝ) ≤ z := by exact_mod_cast h.pos
theorem realpos : 0 < (z:ℝ) := Nat.cast_pos.mpr h.pos
theorem span_ge : t^2 ≤ R := by rw [h.clock,span]; exact Nat.le_self_pow (by decide) _
theorem duration : t ≤ R := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h.span_ge
theorem rate : 0 < R := h.time.trans_le h.duration
theorem distance : 16 ≤ B := by have := h.speed; have := h.rate; omega
theorem small_drift : 33*B ≤ z := by have := h.small; omega
theorem small_span : R ≤ z := by have := h.small_drift; have := h.speed; omega
theorem height : z ≤ H := by rw [h.side]; exact Nat.le_self_pow (by have := h.high; omega) _
theorem pad : 33*B ≤ H := h.small_drift.trans h.height
theorem height_pos : 0 < H := h.pos.trans_le h.height
theorem kpos : 0 < K := by have := h.count; omega
theorem fits : 54*K ≤ B/16 := by have := h.room; have := h.speed; have := h.duration; omega
theorem square : H = b^(100010*t) := by
  rw [h.side,h.power,h.radix.exp,h.index,← pow_mul]
  congr 1; ring

end Sizing

def Sizing.layout (h : Sizing b g K t v z H R B σ) : Layout H where
  b := b
  d := 0
  h := 100010*t
  n := 0
  B := B
  K := K
  a := t^2
  σ := σ
  o := fun _ => 2
  side := h.square
  scale := h.radix.regime
  growth := h.radix.growth
  height := le_rfl
  positive := h.kpos
  speed := h.distance
  room := h.fits
  gap := by have := h.distance; have := h.pad; omega

end Schedule
end Mott
