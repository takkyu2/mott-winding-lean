module

public import Mott.ReturnBill
public import Mott.Bootstrap

/-! # Returning to the unconditional law of the physical switches -/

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

variable [Fintype ι] {ε q δ : ℝ}


def passes (F : Atlas ι p N M H) (ℓ : Layout H) (C S : ℕ)
    (P T : Finset (Port p N M)) (G : Toss ι → ℕ → Point → Prop)
    (z : Port p N M) (c : Toss ι) :=
  F.Ground ℓ (F.search ℓ.B C S T) P c (G c) ∧ F.reached ℓ C S z c ∧
    ℓ.trace (G c) (F.box z)

theorem Trial.returns (h : F.Trial ℓ A T) (ha : ∀ X, A X → F.Sound ℓ.B X)
    (hr : RangeOK ℓ C S M) (ht : T ⊆ P) (hq : 0 < q) (hs : 0 < S)
    (hd : 2*(ℓ.cost*ℓ.K) ≤ S*q^2)
    {G : Toss ι → ℕ → Point → Prop}
    (hg : ∀ z ∈ T, (fair ι).law.event (fun c => ¬F.passes ℓ C S P T G z c) ≤ δ) :
    ∑ z ∈ T, (fair ι).law.event (fun c => nextPin (F.machine.run c) P z ∈ T) ≤
      T.card * (q+δ) := by
  let Y := F.search ℓ.B C S T
  apply F.machine.mean_bound (fair _) (F.machine.expose P (Y.asked F.machine)) ht
    (fun z c => ¬F.passes ℓ C S P T G z c) hg
  intro c
  exact h.paid ha hr (Y.current F.clock.toBuilt ht c) _
    (G := G c) (fun _ _ h' => by_contra h') hq hs hd

def Avoid (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) (ε : ℝ)
    (P : Finset (Port p N M)) :=
  F.machine.Avoiding (fair _) (F.Trial ℓ A) ε P

theorem cutoff_bootstrap (ha : ∀ X, A X → F.Sound ℓ.B X)
    (hr : RangeOK ℓ C S M) (hq : 0 < q) (hs : 0 < S)
    (hd : 2*(ℓ.cost*ℓ.K) ≤ S*q^2) (he : 0 < ε) (hδ : q+δ ≤ ε^4)
    (hg : ∀ E T, E₀ ⊆ E → OnCuts E → F.Trial ℓ A T → T.Nonempty → Disjoint T E →
      F.Avoid ℓ A ε (T ∪ E) →
        ∃ G, ∀ z ∈ T, (fair ι).law.event (fun c => ¬F.passes ℓ C S (T ∪ E) T G z c) ≤ δ)
    (ht : E₀ ⊆ P) (hp : OnCuts P) :
    F.Avoid ℓ A ε P := by
  induction hn : (univ \ P).card using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    intro T hT hP
    rcases eq_empty_or_nonempty T with h|h
    · subst T
      rw [card_empty,pow_zero]
      exact ((fair ι).law.event_le _).trans_eq (fair ι).total
    have hsub : univ \ (T ∪ P) ⊂ univ \ P := by
      refine ⟨sdiff_subset_sdiff (subset_refl _) subset_union_right,?_⟩
      obtain ⟨a,ha⟩ := h
      intro hw
      exact (mem_sdiff.mp (hw (mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hP ha⟩))).2
        (mem_union_left _ ha)
    have hc : OnCuts (T ∪ P) :=
      fun z hz => (mem_union.mp hz).elim (hT.oncuts z) (hp z)
    have hi := ih _ ((card_lt_card hsub).trans_eq hn) (ht.trans subset_union_right) hc rfl
    obtain ⟨G,hh⟩ := hg P T ht hp hT h hP hi
    exact F.machine.avoid (fair _) hP he ((hT.returns ha hr subset_union_left hq hs hd hh).trans
      (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)))

end Atlas
end Mott
