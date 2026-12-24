module

public import Mott.Retained

/-! # Closing the multicut pin induction and the enlarged trial return estimate -/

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

variable {ε q δ : ℝ}

variable {V : Finset Point}

variable [Fintype ι]


omit [DecidableEq ι] [Fintype ι] in
theorem union_cuts (ht : OnCuts T) (hp : OnCuts P) : OnCuts (T ∪ P) :=
  fun z hz => (mem_union.mp hz).elim (ht z) (hp z)

namespace Season
variable (h : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
  (hu : Seed ℓ A U)
include h hc hu

theorem avoid (he : F.pins U ⊆ P) (hp : OnCuts P) :
    F.Avoid ℓ (ℓ.useful A) ε P := by
  refine cutoff_bootstrap h.sound hc.rows (pow_pos hc.positive 5)
    hc.duration hc.price hc.positive hc.quartic ?_ he hp
  intro E T he' hE ht _ hd hi
  exact ⟨_,fun z hz => h.pass_bound hc hi hu ht (union_cuts ht.oncuts hE)
    (he'.trans subset_union_right) (Disjoint.mono_right he' hd) hz⟩

theorem count_return (he : F.pins U ⊆ P) (hp : OnCuts P)
    (ht : F.Trial ℓ (ℓ.useful A) T) (hd : Disjoint T P) :
    (fair ι).law.eval (fun c => (returns (F.machine.run c) (T ∪ P) T : ℝ)) ≤ T.card*ε^4 := by
  have hP := union_cuts ht.oncuts hp
  have he' := he.trans (subset_union_right (s₁ := T))
  have hi := h.avoid hc hu he' hP
  have hh := ht.returns h.sound hc.rows subset_union_left (pow_pos hc.positive 5)
    hc.duration hc.price (fun z hz =>
      h.pass_bound hc hi hu ht hP he' (Disjoint.mono_right he hd) hz)
  simp only [returns_eq,Weighted.eval_sum]
  exact hh.trans (mul_le_mul_of_nonneg_left hc.quartic (Nat.cast_nonneg _))

end Season

omit [Fintype ι] in
theorem single_trial (hh : 8 ≤ ℓ.σ^2) (hz : F.Listed z) (hu : A (F.box z)) :
    F.Trial ℓ A {z} := by
  refine regroup (spread_one _ _ (F.box z)) hh ?_ ?_ ?_ ?_ ?_
  · simp
  · intro X _
    exact (card_filter_le _ _).trans (by rw [card_singleton]; exact ℓ.positive)
  · simpa
  · simpa
  simp

theorem Avoid.single (h : F.Avoid ℓ A ε P) (he : 0 < ε)
    (hh : 8 ≤ ℓ.σ^2) (hz : F.Listed z) (hu : A (F.box z)) :
    (fair ι).law.event (fun c => ¬Live (F.machine.run c) P z) ≤ ε := by
  simpa using h.event he.le (single_trial hh hz hu)

end Atlas
end Mott
