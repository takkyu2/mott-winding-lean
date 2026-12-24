module

public import Mott.Trail

/-! # A single spacing scale suffices to charge a family of cut points -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}

variable {A : Point → Prop}

variable {G : ℕ → Point → Prop} {Q : Point → Prop} {w : Point}


variable {s : ℝ}

theorem grow_price (hs : 2 ≤ s) (hm : 4^k*(m:ℝ) ≤ (s^k)^2) (hk : k ≤ n) :
    4^n*(m:ℝ) ≤ (s^n)^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,pow_add,mul_pow,mul_right_comm]
  refine mul_le_mul hm ?_ (by positivity) (by positivity)
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _

theorem spaced_sparse {f : Fin m → Point} (hh : 0 < H) (hb : 0 < b) (hs : 2 ≤ s)
    (hm : 4^k*(m:ℝ) ≤ (s^k)^2)
    (hf : ∀ i j, i ≠ j → ¬Near (H*b^k) (f i) (f j)) :
    Sparse b d s 1 univ (parent H ∘ f) := by
  intro j hj y
  rw [one_mul]
  let T := univ.filter (fun i => parent (b^j) ((parent H ∘ f) i) = y)
  by_cases h : k ≤ j
  · have ht : T.card ≤ m := (card_filter_le _ _).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)).trans
      (grow_price hs hm h)
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi u hu
    by_contra he
    have hq := (mem_filter.mp hi).2.trans (mem_filter.mp hu).2.symm
    apply hf i u he
    simp only [Function.comp_apply,← parent_mul] at hq
    exact (same_block (by positivity) hq).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega)))
  exact grow_price hs (k := 0) (m := T.card) (by simpa using ht)
    (Nat.zero_le _)

end BoxGrid
end Mott
