module

public import Mott.Crowd

/-! # Explicit powers for the local observation test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}

namespace Chime
variable {P : PM (Chime L)} {a b d j r : ℕ} {u v w : List (Ringing L)}
  {X : Fin k → Site L}


theorem Pace.lazy (ht : Pace b ρ) (hb : 16 ≤ b) : Circle.Lazy (2*ρ) := by
  have he : (16:ℝ) ≤ b := by exact_mod_cast hb
  exact ⟨mul_nonneg (by norm_num) ht.nonneg,by
    linarith only [ht.maximum,mul_le_mul_of_nonneg_right he ht.nonneg]⟩

theorem wait_bound [NeZero L] (ht : Pace b ρ) (hp : Full P ρ)
    (hb : 16 ≤ b) (ha : 2^48 ≤ a) (hk : 48*k^2 ≤ a) (hL : 16384*a^2 ≤ L)
    (X : Fin k → Site L) :
    ((ringing P).words (a^8*b)).event (fun w => ¬disperse (1024*a) X w) ≤ 1/4 := by
  have h₀ : 0 < a := by omega
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast h₀
  have h₂ : (2:ℝ)^48 ≤ a := by exact_mod_cast ha
  have hv : (48:ℝ)*k^2 ≤ a := by exact_mod_cast hk
  have hr : 1024*a < L := lt_of_lt_of_le (by nlinarith [Nat.le_self_pow (show 2 ≠ (0:ℕ) by decide) a]) hL
  have hm : 0 < 16384*a^2 := by positivity
  refine (disperse_bound hp (ht.lazy hb) (δ := 1/a) (by positivity) hr hm hL ?_ ?_ X).trans ?_
  · push_cast
    field_simp
    nlinarith
  · push_cast
    field_simp
    have he := mul_le_mul_of_nonneg_left ht.minimum (pow_nonneg (Nat.cast_nonneg (α := ℝ) a) 2)
    have hf := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) a)
    linarith only [he,hf,h₁]
  field_simp
  linarith only [hv]

theorem watch [NeZero L] (ht : Pace b ρ) (hp : Full P ρ)
    (hb : 16 ≤ b) (ha : 2^48 ≤ a) (hk : 48*k^2 ≤ a) (hL : 16384*a^2 ≤ L)
    (ho : 7*((L^3:ℕ):ℝ) * Real.exp (-(a:ℝ)/32) ≤ 1/4)
    (hn : a^10*b ≤ n) :
    ((ringing P).words n).event (fun w => ¬Every L k a (1024*a) w) ≤
      ((L^3:ℕ):ℝ)^k * (1/2:ℝ)^a := by
  refine every_bound (fun X => one_try ht hp ho (wait_bound ht hp hb ha hk hL X)) ?_
  refine le_trans ?_ hn
  rw [← Nat.add_mul,← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have hh : a ≤ a^8 := Nat.le_self_pow (by decide) _
  have hd := Nat.mul_le_mul_left (a^8) (show 2 ≤ a by omega)
  calc
    _ ≤ a * (a^8 * a) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end Chime
end Mott
