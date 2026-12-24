module

public import Mott.Subdivision

/-! # One sample per stratum is sparse at every intermediate level -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {G : ℕ → Point → Prop} {f e : Point → ℝ} {s : ℝ}

variable {j l : ℕ} {T : Finset E} {a : E → Point}

theorem parent_extend (h : j ≤ k) (x : Point) :
    parent (b^(k-j)) (parent (b^j) x) = parent (b^k) x := by
  rw [← parent_mul,← pow_add,Nat.add_sub_of_le h]

theorem fewer_fine (hi : Set.InjOn (parent (b^k) ∘ a) T) (h : j ≤ k) (x : Point) :
    (T.filter fun i => parent (b^j) (a i) = x).card ≤ 1 := by
  refine card_le_one.mpr fun i ha u hb => hi (mem_filter.mp ha).1 (mem_filter.mp hb).1 ?_
  rw [Function.comp_apply,Function.comp_apply,← parent_extend h,← parent_extend h,
    (mem_filter.mp ha).2,(mem_filter.mp hb).2]

theorem fewer_coarse (hb : 0 < b) (hi : Set.InjOn (parent (b^k) ∘ a) T) (h : k ≤ j) (x : Point) :
    (T.filter fun i => parent (b^j) (a i) = x).card ≤ (b^(j-k))^3 := by
  rw [← tiles_card (b^(j-k)) x]
  refine card_le_card_of_injOn (parent (b^k) ∘ a) (fun i hh => ?_)
    (hi.mono (filter_subset _ _))
  rw [Finset.mem_coe,mem_tiles (by positivity),Function.comp_apply,parent_extend h]
  exact (mem_filter.mp hh).2

theorem interp_power {s : ℝ} (hs : 1 ≤ s) (hb : s ≤ (b:ℝ)^3)
    (hj : k ≤ j) (hl : j ≤ l) (hh : ((b:ℝ)^(l-k))^3 ≤ s^l) :
    ((b:ℝ)^(j-k))^3 ≤ s^j := by
  have hp := zero_lt_one.trans_le hs
  apply le_of_mul_le_mul_right _ (pow_pos hp (l-j))
  rw [← pow_add,Nat.add_sub_of_le hl]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hb (l-j))
    (by positivity : 0 ≤ ((b:ℝ)^(j-k))^3)).trans ?_
  rw [pow_right_comm (b:ℝ) 3,← mul_pow,← pow_add,show j-k+(l-j) = l-k by omega]
  exact hh

theorem sparse_strata (hr : Regime b s) (hg : 2 ≤ s)
    (hi : Set.InjOn (parent (b^k) ∘ a) T)
    (hc : T.card ≤ (b^(l-k))^3) (hm : (4:ℝ)^l * ((b:ℝ)^(l-k))^3 ≤ (s^l)^2)
    {K : ℝ} (hK : 1 ≤ K) : Sparse b d s K T a := by
  let q := s^2/4
  have hu : 1 ≤ q := by unfold q; nlinarith
  have hb : q ≤ (b:ℝ)^3 := by
    have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from by have := hr.wide; omega)
    have hh := pow_le_pow_right₀ hb (by decide : 1 ≤ 3)
    rw [pow_one] at hh
    unfold q; nlinarith only [hh,hr.margin,sq_nonneg s]
  have he : ((b:ℝ)^(l-k))^3 ≤ q^l := by
    unfold q
    rw [div_pow,pow_right_comm s,le_div_iff₀ (by positivity),mul_comm]; exact hm
  intro j _ x
  suffices hh : ((T.filter fun i => parent (b^j) (a i) = x).card : ℝ) ≤ q^j by
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (4:ℝ)^j)).trans ?_
    unfold q
    rw [div_pow,pow_right_comm s,mul_div_cancel₀ _ (by positivity)]
    exact le_mul_of_one_le_left (sq_nonneg _) hK
  by_cases hj : j ≤ k
  · exact (show ((T.filter fun i => parent (b^j) (a i) = x).card : ℝ) ≤ 1 by
      exact_mod_cast fewer_fine hi hj x).trans (one_le_pow₀ hu)
  by_cases hl : j ≤ l
  · refine le_trans ?_ (interp_power hu hb (by omega : k ≤ j) hl he)
    exact_mod_cast fewer_coarse (by have := hr.wide; omega : 0 < b) hi (by omega : k ≤ j) x
  refine (Nat.cast_le.mpr ((card_filter_le _ _).trans hc)).trans ?_
  push_cast
  exact he.trans (pow_le_pow_right₀ hu (by omega))

end BoxGrid
end Mott
