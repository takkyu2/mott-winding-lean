module

public import Winding.OverlapSize
public import Mott.ClockBase

/-! # A common clock with a finite sequence of local error rates

There are J+1 charts along each axis, where J = 48b depends only on the fixed radix.
A path from the initial chart to any chart in dimension three has at most 3J steps.
We spend successive sixteenth roots of the master precision. All powers
are fixed before the thermodynamic and hopping quantifiers.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

open Filter Schedule
set_option exponentiation.threshold 200000

namespace ScaleChoice
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}

def factor (b : ℕ) := 16^(3*chartCount b+1)
def unitAt (b y j : ℕ) := y^(16^(3*chartCount b-j))
def attempts (Y : ℕ) := Y^12
def allowance (Y : ℕ) : ℝ := 1 / (16*(attempts Y:ℝ))
def precision (Y : ℕ) : ℝ := 1 / Y
def target (z : ℕ) : ℝ := 1024 * precision z

theorem factor_pos (b : ℕ) : 0 < factor b := by unfold factor; positivity
theorem lower_unit (b y j : ℕ) : y ≤ unitAt b y j :=
  Nat.le_self_pow (by positivity) _

theorem upper_unit (hy : 0 < y) (b j : ℕ) : (unitAt b y j)^16 ≤ y^factor b := by
  unfold unitAt factor
  rw [← pow_mul,← pow_succ]
  exact Nat.pow_le_pow_right hy (Nat.pow_le_pow_right (by decide) (by omega))

theorem next_unit_full (hj : j < 3*chartCount b) (y : ℕ) :
    (unitAt b y (j+1))^16 = unitAt b y j := by
  unfold unitAt
  rw [← pow_mul,← pow_succ,show 3*chartCount b-(j+1)+1 = 3*chartCount b-j by omega]

theorem next_unit (hj : j < chartCount b) (y : ℕ) :
    (unitAt b y (j+1))^16 = unitAt b y j :=
  next_unit_full (by omega) y

theorem bigger_sizing (h : Radix b g σ) (hv : v = g*100010) (hk : 200000+3*v ≤ K) :
    ∀ᶠ t : ℕ in atTop,
      Sizing b g K t v (2^t) ((2^t)^v) (Schedule.span t) (Schedule.drift t) σ := by
  filter_upwards [eventually_ge_atTop 100000,eventually_ge_atTop (128*exponent v K),
    eventually_ge_atTop (2^48),eventually_ge_atTop (48*(tolerance K)^2),
    eventually_ge_atTop (54*K),eventually_ge_atTop (2*b^6),Schedule.local_bound,option_bound K,
    expense_bound b K σ] with t ht he hw hd hr hf hs ho hc
  exact ⟨h,hv,by have := h.large; omega,hk,ht,he,hw,hd,hr,rfl,hf.trans (below_binary _),
    rfl,rfl,rfl,hs,ho,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc⟩

structure Fit (b g K t v z H R B y : ℕ) (σ : ℝ) : Prop where
  size : Sizing b g K t v z H R B σ
  hierarchy : z = y^factor b
  extra : factor b * (100003+3*v) + 32768 ≤ K
  base : 100000 ≤ y
  budget : 2*b^12 ≤ y
  small : 16777216*(B+1) ≤ y
  early : 4*size.layout.cost * K ≤ y

theorem bounds (T b K : ℕ) (σ : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      16777216*(Schedule.drift (T*j)+1) ≤ 2^j ∧
      4*spatialCost b σ (Schedule.drift (T*j)) (travelCost (Schedule.drift (T*j)) ((T*j)^2)) * K ≤ (2:ℝ)^j := by
  apply Filter.Eventually.and
  · suffices Moderate (fun j : ℕ => (↑(16777216*(Schedule.drift (T*j)+1):ℕ):ℝ)) by
      filter_upwards [this.eventual] with j h using by exact_mod_cast h
    unfold Schedule.drift Schedule.span
    push_cast
    repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
      apply Moderate.add | apply Moderate.mul
  apply Moderate.eventual
  unfold spatialCost expenseFactor BoxGrid.allowance travelCost amplification Schedule.drift Schedule.span
  push_cast
  repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem fit_eventually (h : Radix b g σ) :
    ∀ᶠ j : ℕ in atTop, ∃ K v z H R B, Fit b g K (factor b*j) v z H R B (2^j) σ := by
  let v := g*100010
  let K := 200000+3*v+factor b*(100003+3*v)+32768
  obtain ⟨t,ht⟩ := eventually_atTop.mp (bigger_sizing h (rfl : v = g*100010)
    (by unfold K; omega : 200000+3*v ≤ K))
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop 100000,
    eventually_ge_atTop (2*b^12),bounds (factor b) b K σ] with j hj hh hb hm
  have hs := ht (factor b*j) (hj.trans (Nat.le_mul_of_pos_left _ (factor_pos _)))
  refine ⟨K,v,_,_,_,_,hs,?_,by unfold K; omega,hh.trans (below_binary _),
    hb.trans (below_binary _),hm.1,?_⟩
  · rw [← pow_mul,Nat.mul_comm]
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hm.2

end ScaleChoice
end Mott.Wind
