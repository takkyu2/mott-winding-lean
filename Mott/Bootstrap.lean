module

public import Mott.HighPath

/-! # Induction with an enlarged pin set -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]

variable {α : Type} [Finite α] {x y : Toss ι} {P E T : Finset α}


namespace Switches
variable {Γ : Type} {D : Switches ι α} {H : Toss ι → Γ} {F : Finset ι}
  {i : ι} {a b : α}


variable [Fintype ι] [DecidableEq α] (C : Coins ι)
  {S : Finset α → Prop} {p : ℝ} {E₀ : Finset α}

def Avoiding (D : Switches ι α) (S : Finset α → Prop) (p : ℝ) (E : Finset α) :=
  ∀ T : Finset α, S T → Disjoint T E →
    C.law.event (fun x => ∀ j ∈ T, ¬Live (D.run x) E j) ≤ p ^ T.card

theorem bootstrap (D : Switches ι α) (hp : 0 < p)
    (hs : ∀ E T : Finset α, E₀ ⊆ E → S T → T.Nonempty → Disjoint T E →
      D.Avoiding C S p (T ∪ E) →
        ∑ j ∈ T, C.law.event (fun x => nextPin (D.run x) (T ∪ E) j ∈ T) ≤
          T.card * p ^ 4)
    (h₀ : E₀ ⊆ E) : D.Avoiding C S p E := by
  let _ := Fintype.ofFinite α
  induction hd : (univ \ E).card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    intro T ht he
    rcases eq_empty_or_nonempty T with h|h
    · subst T
      rw [card_empty,pow_zero]
      exact (C.law.event_le _).trans_eq C.total
    refine D.avoid C he hp (hs _ _ h₀ ht h he ?_)
    have hsub : univ \ (T ∪ E) ⊂ univ \ E := by
      refine ⟨sdiff_subset_sdiff (subset_refl _) subset_union_right,?_⟩
      obtain ⟨a,ha⟩ := h
      intro hw
      exact (mem_sdiff.mp (hw (mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp he ha⟩))).2
        (mem_union_left _ ha)
    exact ih _ ((card_lt_card hsub).trans_eq hd) (h₀.trans subset_union_right) rfl

omit [Finite α] [DecidableEq α] in
theorem Avoiding.one (h : D.Avoiding C S p E) (ht : S {a}) :
    C.law.event (fun x => ¬Live (D.run x) E a) ≤ max p 0 := by
  by_cases ha : a ∈ E
  · have hh (x : Toss ι) : Live (D.run x) E a := ⟨a,ha,.rfl⟩
    simp only [Weighted.event_flag,show ∀ x, flag (¬Live (D.run x) E a) = 0 from
      fun x => flag_zero (not_not.mpr (hh x)),Weighted.eval_const,zero_mul,le_max_right]
  have he := h _ ht (disjoint_singleton_left.mpr ha)
  simpa using he.trans
    (le_max_left _ (0:ℝ))

theorem mean_bound (D : Switches ι α) (H : Toss ι → Γ) (ht : T ⊆ P)
    (b : α → Toss ι → Prop) {q e : ℝ}
    (hb : ∀ j ∈ T, C.law.event (b j) ≤ e)
    (hc : ∀ x, (∑ j ∈ T, D.drain C H P T x j) ≤
      q * T.card + ∑ j ∈ T, flag (b j x)) :
    ∑ j ∈ T, C.law.event (fun x => nextPin (D.run x) P j ∈ T) ≤
      T.card * (q + e) := by
  rw [← D.return_mean C H ht]
  refine (C.law.eval_mono (g := fun x => q * T.card + ∑ j ∈ T, flag (b j x)) fun x _ =>
    hc x).trans ?_
  rw [Weighted.eval_add,Weighted.eval_const,C.total,mul_one,Weighted.eval_sum]
  have he : (∑ j ∈ T, C.law.eval fun x => flag (b j x)) ≤ ∑ _ ∈ T, e :=
    sum_le_sum fun j hj => hb j hj
  rw [sum_const,nsmul_eq_mul] at he
  rw [mul_add,mul_comm _ q]
  exact add_le_add le_rfl he

end Switches
end Mott
