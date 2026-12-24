module

public import Winding.PlotCenters

/-! # Paying for a full arena even after selecting a centre by its observed density -/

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

theorem price_unit (hb : 1024 ≤ b) (e : FineRate b ε) :
    (b:ℝ)^24 * ((b:ℝ)^54 * (2*ε^7)) ≤ 1/128 := by
  have hp := e.pos
  have hh : (1024:ℝ) ≤ b := by exact_mod_cast hb
  have hu : (1024:ℝ) ≤ (b:ℝ)^6 := hh.trans (le_self_pow₀ (by linarith) (by decide))
  have he : ((b:ℝ)^12*ε)^7 ≤ 1 := pow_le_one₀ (by positivity) e.low
  calc
    _ ≤ (b:ℝ)^6/1024 * ((b:ℝ)^24 * ((b:ℝ)^54 * (2*ε^7))) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    _ = ((b:ℝ)^12*ε)^7/512 := by ring
    _ ≤ _ := by linarith

theorem arena_price (hb : 1024 ≤ b) (e : FineRate b ε) (k : ℕ) :
    ((b:ℝ)^54 * (2*ε^7))^(2^k) ≤ density b k * (1/128)^(2^k) := by
  have hp := e.pos
  have hl : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  rw [density,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (price_unit hb e) (2^k))
  rw [mul_pow ((b:ℝ)^24),← pow_mul (b:ℝ) 24]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl
    (Nat.mul_le_mul_left 24 Nat.lt_two_pow_self)) (by positivity)

theorem density_le (hb : 1 ≤ b) (k : ℕ) : density b k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hb))

theorem price_sum (hb : 1024 ≤ b) (e : FineRate b ε) (hd : 0 ≤ D) (X : Point) (k : ℕ) :
    (arena b k X).card * (D * (2*ε^7)^(2^k)) ≤
      density b k * (D * (1/128)^(2^k)) := by
  have hp := e.pos
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (arena_bound (by omega : 3 ≤ b) k X))
    (by positivity)).trans ?_
  rw [Nat.cast_pow,Nat.cast_pow,mul_left_comm,← mul_pow,mul_left_comm (density b k)]
  exact mul_le_mul_of_nonneg_left (arena_price hb e _) hd

theorem lots_price (e : FineRate b ε) (hd : 0 ≤ D) (hw : W ∈ arena b k X)
    (P : Weighted Ω) {F : Ω → Prop} (f : Finset Point → Ω → Prop)
    (hf : ∀ ω ∈ P.dom, F ω → ∃ V ∈ lots W, f V ω)
    (hh : ∀ V ∈ lots W, P.event (f V) ≤ D * (ε^15)^V.card) :
    P.event F ≤ D * (2*ε^7)^(2^k) := by
  have hp := e.pos
  have he (V) (hv : V ∈ lots W) : P.event (f V) ≤ D*(ε^7)^(2^k) := by
    refine (hh _ hv).trans (mul_le_mul_of_nonneg_left ?_ hd)
    have := (mem_filter.mp hv).2
    have := (arena_spec hw).1
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one hp.le (e.small.trans (by norm_num)) (by omega)
  refine (P.event_union _ f hf).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hl : (lots W).card ≤ 2^(2^k) :=
    (card_filter_le _ _).trans_eq ((card_powerset _).trans (by rw [(arena_spec hw).1]))
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_left_comm]

end Mott.Wind.Plots
