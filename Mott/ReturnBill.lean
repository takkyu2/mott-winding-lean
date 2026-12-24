module

public import Mott.Precursors

/-! # Deterministic cost of conditional returns, including failed searches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}


theorem pay_average {U V : Finset E} {w : E → ℝ} {q D : ℝ}
    (hv : V ⊆ U) (hq : 0 < q) (hs : 0 < S) (hd : 2*D ≤ S*q^2)
    (h : S * (∑ v ∈ V, w v ^ 2) ≤ D * (2*U.card)) :
    ∑ v ∈ V, w v ≤ q*U.card := by
  have h₁ : (∑ v ∈ V, w v^2) ≤ q^2 * U.card := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hs : 0 < (S:ℝ))
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) U.card)])
  have h₂ := sum_le_sum (s := V) (fun v _ =>
    show 2*q*w v ≤ w v^2 + q^2 by linarith [sq_nonneg (w v-q)])
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card hv) : (V.card:ℝ) ≤ U.card) (sq_nonneg q)
  apply le_of_mul_le_mul_left _ hq
  linarith only [h₁,h₂,h₃]

theorem pay_exceptions {U : Finset E} {w : E → ℝ} {q : ℝ}
    (b : E → Prop) (hw : ∀ v, w v ∈ Set.Icc (0:ℝ) 1)
    (h : ∑ v ∈ U.filter (fun v => ¬b v ∧ 0 < w v), w v ≤ q*U.card) :
    ∑ v ∈ U, w v ≤ q*U.card + ∑ v ∈ U, flag (b v) := by
  refine le_trans ?_ (add_le_add_left h _)
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases hb : b v
  · rw [flag_one hb,ite_eq_right (fun h' => h'.1 hb),zero_add]
    exact (hw v).2
  rw [flag_zero hb,add_zero]
  split
  · exact le_rfl
  next hp => exact le_of_not_gt fun h' => hp ⟨hb,h'⟩

namespace Trial
variable (h : F.Trial ℓ A T) (ha : ∀ X, A X → F.Sound ℓ.B X)
  (hr : RangeOK ℓ C S M)
  [Fintype ι] (I : Current (F.search ℓ.B C S T) F.machine P c)

include h ha hr


theorem bill (hg : F.Ground ℓ (F.search ℓ.B C S T) P c G)
    {V : Finset (Port p N M)} (hv : V ⊆ T)
    (he : ∀ v ∈ V, 0 < I.inflow v ∧ F.reached ℓ C S v c ∧ ℓ.trace G (F.box v)) :
    S * (∑ z ∈ V, I.inflow z ^ 2) ≤ ℓ.cost * ℓ.K * (2*T.card) := by
  have hn := (card_le_card hv).trans h.count
  exact hg.high I (Nat.cast_nonneg _) (Sparse.mono h.light hv) (by exact_mod_cast hn)
    (fun _ _ => (I.in_unit _).1) (fun z hz =>
      h.many ha hr I (hv hz) (he z hz).1 (he z hz).2.1 (he z hz).2.2)

theorem paid (bad : Port p N M → Prop)
    (hg : ∀ z ∈ T, ¬bad z → F.Ground ℓ (F.search ℓ.B C S T) P c G ∧
      F.reached ℓ C S z c ∧ ℓ.trace G (F.box z))
    {q : ℝ} (hq : 0 < q) (hs : 0 < S) (hd : 2*(ℓ.cost*ℓ.K) ≤ S*q^2) :
    ∑ z ∈ T, I.inflow z ≤ q*T.card + ∑ z ∈ T, flag (bad z) := by
  apply pay_exceptions bad I.in_unit
  let V := T.filter (fun z => ¬bad z ∧ 0 < I.inflow z)
  change (∑ z ∈ V, I.inflow z) ≤ _
  rcases eq_empty_or_nonempty V with he|he
  · rw [he,sum_empty]; positivity
  obtain ⟨z,hz⟩ := he
  have he' (v) (hv : v ∈ V) := hg v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1
  exact pay_average (filter_subset _ _) hq hs hd (h.bill ha hr I (he' z hz).1
    (filter_subset _ _) (fun v hv => ⟨(mem_filter.mp hv).2.2,(he' v hv).2⟩))

end Trial
end Atlas
end Mott
