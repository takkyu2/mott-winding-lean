module

public import Winding.Prize
public import Mott.Growth

/-! # Choosing the merging parameters before the hopping ratio and the volume -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

/-- The numerical data governing the bounded number of markers. -/
structure Markers (H M : ℕ) (c ζ : ℝ) where
  K : ℕ
  x : ℝ
  τ : ℝ
  b : ℝ
  count : 0 < K
  pos : 0 < x
  short : x ≤ 1
  threshold : 0 < τ
  amount : 0 < b
  valid : Allowance K τ b
  fee : 4*c*(2*x*absorberFactor H M + (1-x)^K) + K*τ ≤ ζ/4

theorem markers (hH : 0 < H) (M : ℕ) (hc : 0 < c) (hζ : 0 < ζ) :
    Nonempty (Markers H M c ζ) := by
  have ha := absorberFactor_pos hH M
  let x := min 1 (ζ/(128*c*absorberFactor H M))
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := min_le_left _ _
  have hl := (le_div_iff₀ (show 0 < 128*c*absorberFactor H M by positivity)).mp
    (show x ≤ ζ/(128*c*absorberFactor H M) from min_le_right _ _)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hx')
    (by linarith only [hx] : 1-x < 1)
  obtain ⟨K,hK,he⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ζ/(64*c))))).exists
  have hk : 0 < K := hK
  let τ := ζ/(16*K)
  have hh : 0 < τ := by unfold τ; positivity
  obtain ⟨b,hb,hu⟩ := one_budget hk hh
  refine ⟨⟨K,x,τ,b,hk,hx,hx',hh,hb,hu,?_⟩⟩
  have hv := (lt_div_iff₀ (show (0:ℝ) < 64*c by positivity)).mp he
  have hw : τ*(16*K) = ζ := div_mul_cancel₀ ζ (by positivity)
  linarith only [hl,hv,hw,hζ]

theorem small_reserve (h : Climb ℓ g u z L) (e : ClimbExtra ℓ N M z D ε r)
    {k : ℕ} (hk : 1 ≤ k) : 1/(z:ℝ)^k ≤ ε := by
  refine (small_weaken h.one hk).trans ?_
  rw [pow_one]
  exact e.tail.trans (pow_le_of_le_one e.grant.le (e.tiny.trans (by norm_num)) (by decide))

theorem marker_fees (h : Climb ℓ g u z L) (e : ClimbExtra ℓ N M z D ε r)
    (R : Markers H M (coverCost ℓ.b) ζ) (hk : R.K ≤ z) (ht : 1024*ε ≤ ζ) :
    fees ℓ (212*u) (204*u) R.K M (coverCost ℓ.b) R.x R.τ (D*(L:ℝ)^2) ε
      (1/(z:ℝ)^24) (1/(z:ℝ)^10) (1/(z:ℝ)^60) ≤ ζ/2 := by
  have h₁ := small_reserve h e (by decide : 1 ≤ 2000)
  have h₂ := small_reserve h e (by decide : 1 ≤ 24)
  have h₃ := small_reserve h e (by decide : 1 ≤ 60)
  have h₄ := small_reserve h e (by decide : 1 ≤ 210)
  have h₅ := small_reserve h e (by decide : 1 ≤ 1)
  have h₆ := (small_product h.one le_rfl (by decide : 8+1 ≤ 10))
  have h₇ := (small_product h.one
    (show (R.K:ℝ)*(z:ℝ)^8 ≤ (z:ℝ)^9 by
      rw [pow_succ' (z:ℝ) 8]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
    (by decide : 9+1 ≤ 10))
  have he : ε ≤ 1 := e.tiny.trans (by norm_num)
  have h₈ := pow_le_of_le_one e.grant.le he (by decide : 4 ≠ 0)
  have h₉ := pow_le_of_le_one e.grant.le he (by decide : 15 ≠ 0)
  have hx := h.reserve_bound
  rw [h.cap,Nat.cast_pow] at hx
  unfold fees shortCost omitFraction Layout.risk
  rw [h.grid,h.cap,Nat.cast_pow,Nat.cast_pow,pow_zero,pow_one]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h.price_le e,hx,
    R.fee,ht,e.grant]

end Mott.Wind
