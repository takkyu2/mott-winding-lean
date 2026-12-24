module

public import Mott.Layout

/-! # Multiplicities for sets of two-child witnesses -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {r j' t : ℕ} {X Y : Point} {V U W : Finset Point}


theorem count_by {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β}
    {f : α → β} (hm : ∀ x ∈ S, f x ∈ T)
    (hc : ∀ y ∈ T, (S.filter fun x => f x = y).card ≤ k) :
    S.card ≤ T.card*k := by
  have ht := sum_le_sum hc
  have he := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at ht he
  exact he.symm.trans_le ht

def fiberAt (k : ℕ) (U : Finset Point) (X : Point) := U.filter (fun y => parent k y = X)

structure Spread (b n r : ℕ) (U : Finset Point) : Prop where
  size : U.card ≤ r*2^n
  count : ∀ j X, (fiberAt (b^j) U X).card ≤ r*2^j

theorem Spread.mono (h : Spread b n r U) (hv : V ⊆ U) : Spread b n r V :=
  ⟨(card_le_card hv).trans h.size,
    fun j X => (card_le_card (filter_subset_filter _ hv)).trans (h.count j X)⟩

theorem spread_card (h : U.card ≤ r) : Spread b n r U := by
  have ht (k : ℕ) : U.card ≤ r*2^k :=
    h.trans (Nat.le_mul_of_pos_right r (by positivity))
  exact ⟨ht _,fun _ _ => (card_filter_le _ _).trans (ht _)⟩

theorem spread_one (n b : ℕ) (x : Point) : Spread b n 1 {x} :=
  spread_card (by simp)

theorem Spread.lower (h : Spread b n r U)
    (hv : ∀ y ∈ V, parent b y ∈ U)
    (hc : ∀ x ∈ U, (fiberAt b V x).card ≤ 2) :
    Spread b (n+1) r V := by
  have hs : V.card ≤ U.card*2 := count_by hv hc
  refine ⟨hs.trans (by rw [pow_succ,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h.size),?_⟩
  intro j X
  by_cases hr : r = 0
  · subst r; exact (card_filter_le _ _).trans
      (hs.trans (by have := h.size; simp at *; omega))
  cases j with
  | zero =>
    simp only [pow_zero,Nat.mul_one,fiberAt,parent_one]
    exact (card_le_one.mpr (fun _ ha _ hb => (mem_filter.mp ha).2.trans
      (mem_filter.mp hb).2.symm)).trans (Nat.pos_of_ne_zero hr)
  | succ j =>
    have hm (y) (hy : y ∈ fiberAt (b^(j+1)) V X) : parent b y ∈ fiberAt (b^j) U X := by
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      rw [pow_succ',parent_mul] at he
      exact mem_filter.mpr ⟨hv y hy,he⟩
    rw [pow_succ 2,← Nat.mul_assoc]
    exact le_trans (count_by (k := 2) hm (fun z hz =>
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (hc _ (mem_filter.mp hz).1))) (Nat.mul_le_mul_right _ (h.count j X))

theorem Spread.sparse {s : ℝ} (h : Spread b n r U) (hs : 8 ≤ s^2) :
    Sparse b d s r U id := by
  intro j hj X
  have ht : ((fiberAt (b^j) U X).card:ℝ) ≤ (r:ℝ)*2^j := by exact_mod_cast h.count j X
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 4^j)).trans ?_
  rw [mul_left_comm,← mul_pow,← pow_mul,Nat.mul_comm j,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    (Nat.cast_nonneg _)

end BoxGrid
end Mott
