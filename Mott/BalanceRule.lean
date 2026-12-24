module

public import Mott.CycleCount

/-! # A single dyadic band and two short directed arcs account for all errors -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {p t r : ℕ} {f g : Wiring p} {i j a b : Fin p}


def Border (t : ℕ) (f : Wiring p) (i : Fin p) :=
  (orbit f i).card ≤ t ∧ t < 2*(orbit f i).card

def relation (t : ℕ) (f : Wiring p) (i j : Fin p) :=
  2*flag (Long t f i ∧ f.SameCycle i j) - flag (Long t f i)*flag (Long t f j)

theorem relation_range (t : ℕ) (f : Wiring p) (i j : Fin p) :
    |relation t f i j| ≤ 1 := by
  by_cases he : f.SameCycle i j
  · rw [relation,long_same he]
    by_cases hi : Long t f j <;> norm_num [flag,he,hi]
  rw [relation,flag_zero (fun h => he h.2)]
  unfold flag; split_ifs <;> norm_num

theorem FlipAt.join_relation (h : FlipAt f g i j) (hn : ¬ f.SameCycle i j)
    (hi : ¬Border t f i) (hj : ¬Border t f j) :
    numberLong t g - numberLong t f = relation t f i j := by
  rw [h.join_count hn,relation,flag_zero (fun h : Long t f i ∧ f.SameCycle i j => hn h.2)]
  have hh : Long t g i ↔ Long t f i ∨ Long t f j := by
    rw [Long,Long,Long,h.joined_size hn]
    unfold Border at hi hj
    omega
  rw [hh]
  by_cases h₁ : Long t f i <;> by_cases h₂ : Long t f j <;> norm_num [flag,h₁,h₂]

theorem FlipAt.split_relation (h : FlipAt f g i j) (hn : ¬ g.SameCycle i j)
    (hi : ¬ Short f t i j) (hj : ¬ Short f t j i) :
    numberLong t g - numberLong t f = relation t f i j := by
  have h₁ : Long t g i := lt_of_not_ge fun he => hj ((h.symm.join hn).mono he)
  have hn' : ¬g.SameCycle j i := fun he => hn he.symm
  have h₂ : Long t g j := lt_of_not_ge fun he => hi ((h.symm.swap.join hn').mono he)
  have ht := (h.symm.join hn).same.symm
  have hl : Long t f i := by
    rw [Long,h.symm.joined_size hn]; exact lt_of_lt_of_le h₁ (Nat.le_add_right _ _)
  rw [← neg_sub,h.symm.join_count hn,relation,flag_one (And.intro hl ht),
    flag_one hl,flag_one ((long_same ht).mp hl),flag_one h₁,flag_one h₂]
  norm_num

theorem FlipAt.balance (h : FlipAt f g i j) (hne : i ≠ j)
    (hi : ¬Border t f i) (hj : ¬Border t f j)
    (hs : ¬Short f t i j) (hs' : ¬Short f t j i) :
    numberLong t g - numberLong t f = relation t f i j := by
  rcases h.cases hne with ⟨hn,_⟩|⟨_,hn⟩
  · exact h.join_relation hn hi hj
  exact h.split_relation hn hs hs'

theorem relation_error (t : ℕ) (f : Wiring p) (i j : Fin p) :
    |numberLong t (exchangeAt f i j) - numberLong t f - relation t f i j| ≤
      2*(flag (Border t f i) + flag (Border t f j) + flag (Short f t i j) +
        flag (Short f t j i)) := by
  have hr : |numberLong t (exchangeAt f i j) - numberLong t f| ≤ 1 := by
    by_cases he : i = j
    · have ht : exchangeAt f i j = f := by subst j; ext; simp [exchangeAt]
      rw [ht,sub_self,abs_zero]; exact zero_le_one
    exact (exchange_flip f i j).count_range he _
  have hh := (abs_sub _ (relation t f i j)).trans (add_le_add hr (relation_range t f i j))
  have hp := flag_nonneg (Border t f i)
  have hq := flag_nonneg (Border t f j)
  have hu := flag_nonneg (Short f t i j)
  have hv := flag_nonneg (Short f t j i)
  by_cases hi : Border t f i
  · linarith only [hh,hq,hu,hv,flag_one hi]
  by_cases hj : Border t f j
  · linarith only [hh,hp,hu,hv,flag_one hj]
  by_cases hs : Short f t i j
  · linarith only [hh,hp,hq,hv,flag_one hs]
  by_cases hs' : Short f t j i
  · linarith only [hh,hp,hq,hu,flag_one hs']
  have hn : i ≠ j := by rintro rfl; exact hs ⟨0,Nat.zero_le _,rfl⟩
  rw [(exchange_flip f i j).balance hn hi hj hs hs',sub_self,abs_zero]
  positivity

end Mott
