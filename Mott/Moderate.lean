module

public import Mott.Growth

/-! # Fixed polynomial factors in the local clock can be absorbed in one exponential -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter Chime BoxGrid Atlas
namespace Schedule

variable {b g H K a R B j k₀ M C S t v : ℕ} {σ s : ℝ}

def Moderate (f : ℕ → ℝ) := ∃ k : ℕ, ∀ᶠ t : ℕ in atTop, |f t| ≤ (t:ℝ)^k

namespace Moderate
variable {f h : ℕ → ℝ}

theorem const (x : ℝ) : Moderate (fun _ => x) := by
  refine ⟨1,?_⟩
  simpa using (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|) :
    ∀ᶠ t : ℕ in atTop, |x| ≤ (t:ℝ))

theorem linear : Moderate (fun t => (t:ℝ)) := ⟨1,by simp⟩

theorem mul (hf : Moderate f) (hh : Moderate h) : Moderate (fun t => f t*h t) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨n,hn⟩ := hh
  refine ⟨k+n,?_⟩
  filter_upwards [hk,hn] with t h₁ h₂
  rw [abs_mul,pow_add]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)

theorem add (hf : Moderate f) (hh : Moderate h) : Moderate (fun t => f t+h t) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨n,hn⟩ := hh
  refine ⟨k+n+1,?_⟩
  filter_upwards [hk,hn,eventually_ge_atTop 2] with t h₁ h₂ ht
  have hh : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hm : (1:ℝ) ≤ t := by linarith only [hh]
  have ha := h₁.trans (pow_le_pow_right₀ hm (by omega : k ≤ k+n))
  have hb := h₂.trans (pow_le_pow_right₀ hm (by omega : n ≤ k+n))
  rw [pow_succ']
  exact (abs_add_le _ _).trans (by
    linarith only [ha,hb,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (t:ℝ)^(k+n))])

theorem power (d : ℕ) (hf : Moderate f) : Moderate (fun t => (f t)^d) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k*d,?_⟩
  filter_upwards [hk] with t ht
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) ht _

theorem eventual (hf : Moderate f) : ∀ᶠ t : ℕ in atTop, f t ≤ 2^t := by
  obtain ⟨n,hn⟩ := hf
  have he := tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1:ℝ) < 2)
  filter_upwards [hn,he.eventually (gt_mem_nhds zero_lt_one)] with t ht he'
  exact (le_abs_self _).trans (ht.trans ((div_lt_one (by positivity : 0 < (2:ℝ)^t)).mp he').le)

end Moderate

def span (t : ℕ) := (t^2)^10
def drift (t : ℕ) := 256*span t

theorem option_bound (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((32*drift t+1)^3)^K ≤ 2^t := by
  suffices Moderate (fun t : ℕ => (↑(((32*drift t+1)^3)^K:ℕ):ℝ)) by
    filter_upwards [this.eventual] with t h using by exact_mod_cast h
  unfold drift span
  push_cast
  repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem expense_bound (b K : ℕ) (σ : ℝ) :
    ∀ᶠ t : ℕ in atTop, 2*(spatialCost b σ (drift t) (travelCost (drift t) (t^2))*K) ≤ 2^t := by
  apply Moderate.eventual
  unfold spatialCost expenseFactor BoxGrid.allowance travelCost amplification drift span
  push_cast
  repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem local_bound :
    ∀ᶠ t : ℕ in atTop, 16384*(t^2)^2 + 33*drift t + 16388*t ≤ 2^t := by
  suffices Moderate (fun t : ℕ => (↑(16384*(t^2)^2 + 33*drift t + 16388*t:ℕ):ℝ)) by
    filter_upwards [this.eventual] with t h using by exact_mod_cast h
  unfold drift span
  push_cast
  repeat' first | exact Moderate.linear | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

end Schedule
end Mott
