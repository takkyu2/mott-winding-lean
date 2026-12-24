module

public import Mott.Plan

/-! # Uniform speed throughout the backward search -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

open Chime
open scoped Fin.NatCast

theorem Chime.Travels.break_at {u v : List (Chime L)} {x y : Site L} {l : ℕ}
    (h : Travels (u++v) x y l) :
    ∃ z i j, Travels u x z i ∧ Travels v z y j ∧ l = i+j := by
  induction u generalizing x l with
  | nil => exact ⟨x,0,l,.nil _,h,(zero_add _).symm⟩
  | cons c u ih =>
    rw [List.cons_append] at h
    cases h with
    | step b h =>
      obtain ⟨z,i,j,h₁,h₂,rfl⟩ := ih h
      exact ⟨z,_,_,.step b h₁,h₂,(Nat.add_assoc _ _ _).symm⟩

theorem Chime.Slow.append {u v : List (Chime L)} (hu : Slow u n) (hv : Slow v m) :
    Slow (u++v) (n+m) := by
  intro x y l h
  obtain ⟨z,i,j,h₁,h₂,rfl⟩ := h.break_at
  exact Nat.add_le_add (hu _ _ _ h₁) (hv _ _ _ h₂)

theorem prior_append (x : Stamp N M → E) (t : Stamp N M) (l r : ℕ) :
    priorList x t (l+r) = priorList x t l ++ priorList x (rewind t l) r := by
  simp only [priorList,List.ofFn_add (n := l) (m := r),Fin.val_castLE,
    Fin.val_natAdd,Nat.add_assoc,← rewind_add]

theorem prior_prefix (x : Stamp N M → E) (t : Stamp N M) (h : n ≤ m) :
    priorList x t n <+: priorList x t m :=
  ⟨priorList x (rewind t n) (m-n),by rw [← prior_append,Nat.add_sub_of_le h]⟩

theorem prior_row (x : Stamp N M → E) (i : Fin (M+1)) :
    priorList x (cut _ (finRotate _ i)) (N+1) = (forwardList x i).reverse := by
  unfold forwardList priorList cut
  apply List.ext_getElem (by simp)
  intro l h₁ h₂
  have hl : l < N+1 := by simpa using h₁
  rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
  rw [show rewind (finRotate _ i,(0:Fin (N+1))) (l+1) = (i,(⟨l,hl⟩:Fin (N+1)).rev) from
    rewind_rev i ⟨l,hl⟩]
  simp only [Function.comp_apply,scanRow,List.length_ofFn]
  congr 2; apply Fin.ext; simp [Fin.val_rev]

theorem prior_speed {x : Stamp N M → Chime L}
    (h : ∀ i, Slow (forwardList x i) k) (i : Fin (M+1)) (l : ℕ) :
    Slow (priorList x (cut _ i) (l*(N+1))) (l*k) := by
  induction l generalizing i with
  | zero =>
    simp only [zero_mul,priorList,List.ofFn_zero]
    intro a b n hn; cases hn; exact le_rfl
  | succ l ih =>
    obtain ⟨u,rfl⟩ := (finRotate _).surjective i
    rw [Nat.succ_mul,Nat.add_comm _ (N+1),prior_append,prior_row,
      cut,rewind_edge,Nat.succ_mul,Nat.add_comm _ k]
    exact (h u).reverse.append (ih u)

theorem prior_slow {x : Stamp N M → Chime L}
    (h : ∀ i, Slow (forwardList x i) k) (i : Fin (M+1)) (hn : n ≤ m*(N+1)) :
    Slow (priorList x (cut _ i) n) (m*k) :=
  (prior_speed h i m).short (prior_prefix x _ hn).isInfix

end Mott
