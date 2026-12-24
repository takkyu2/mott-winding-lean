module

public import Mott.Radix

/-! # Two integer brackets valid at every sufficiently large side length -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter
open BoxGrid
namespace Atlas

variable {b g u z H N M : ℕ} {σ : ℝ} {ℓ : Layout H}

theorem bracket (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) {v : ℕ} (hv : f v ≤ L) :
    ∃ k, v ≤ k ∧ f k ≤ L ∧ L < f (k+1) := by
  have he : ∃ k, L < f (v+(k+1)) :=
    ⟨L,lt_of_lt_of_le (by omega) (hf _)⟩
  refine ⟨v+Nat.find he,by omega,?_,by rw [Nat.add_assoc]; exact Nat.find_spec he⟩
  cases h : Nat.find he with
  | zero => exact hv
  | succ k => exact le_of_not_gt fun hh => Nat.find_min he (show k < Nat.find he by omega) hh

theorem choose_level (hb : 1 < b) (v : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∃ u, v ≤ u ∧ 2^((b^u)^208) ≤ L ∧ L^12 ≤ 2^((b^u)^210) := by
  let f := fun k : ℕ => 2^((b^k)^208)
  have hf (k : ℕ) : k ≤ f k := calc
    _ ≤ b^k := (below_binary k).trans (Nat.pow_le_pow_left hb k)
    _ ≤ (b^k)^208 := by simpa using
      Nat.pow_le_pow_right (pow_pos (Nat.zero_lt_of_lt hb) k) (show 1 ≤ 208 by decide)
    _ ≤ _ := below_binary _
  let h := max v (12*b^208)
  filter_upwards [eventually_ge_atTop (f h)] with L hL
  obtain ⟨u,hu,h₁,h₂⟩ := bracket f hf hL
  refine ⟨u,(le_max_left _ _).trans hu,h₁,(Nat.pow_le_pow_left h₂.le 12).trans ?_⟩
  have hm : 12*b^208 ≤ b^u := (le_max_right _ _).trans
    (hu.trans ((below_binary _).trans (Nat.pow_le_pow_left hb _)))
  unfold f
  rw [← pow_mul,pow_succ b,mul_pow,mul_assoc]
  refine Nat.pow_le_pow_right (by decide) ?_
  rw [show (b^u)^210 = (b^u)^208*(b^u)^2 from pow_add _ 208 2,mul_comm (b^208)]
  have hp : 0 < b := Nat.zero_lt_of_lt hb
  exact Nat.mul_le_mul_left _ (hm.trans (by simpa using Nat.pow_le_pow_right (pow_pos hp u) (show 1 ≤ 2 by decide)))

theorem choose_depth (hb : 1 < b) (hh : 0 < H) (hL : 6*H*b^n ≤ L) :
    ∃ d, n ≤ d ∧ 6*(H*b^d) ≤ L ∧ L ≤ 6*b*(H*b^d) := by
  have he (k : ℕ) : k ≤ 6*H*b^k := (below_binary k).trans
    ((Nat.pow_le_pow_left hb _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨d,hd,hl,hu⟩ := bracket _ he hL
  refine ⟨d,hd,by rwa [← Nat.mul_assoc],hu.le.trans_eq ?_⟩
  rw [pow_succ]; ring

theorem zone_of_size (ho : ℓ.o = fun _ => 2) (hs : 6*ℓ.sideAt ℓ.d ≤ L) :
    ℓ.zoned L := by
  intro X hx i
  have he := cube_mem.mp hx i
  rw [ho] at he
  have hh := ℓ.width
  have hb : 0 < ℓ.b^ℓ.d := pow_pos ℓ.base_pos _
  have hl := Nat.mul_le_mul_right H he.1
  have hu := Nat.mul_le_mul_right H he.2.le
  have hh' := Nat.le_mul_of_pos_right H hb
  unfold Layout.sideAt at hs
  constructor <;> nlinarith only [hl,hu,hh',hs,hh]

end Atlas
end Mott
