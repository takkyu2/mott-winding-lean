module

public import Winding.InnerSecond

/-! # Ordered cycle pairs and triples without a fixed union -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}


variable {C₀ E : Finset α} (n : Finset α → Finset α → ℝ)

abbrev Bifun (α : Type) := Finset α → Finset α → ℝ

def pairAll (f : Perm α) (F : Bifun α) :=
  ∑ A ∈ loops f, ∑ B ∈ (loops f).erase A, F A B

def triAll (f : Perm α) (F : Trifun α) :=
  ∑ A ∈ loops f, ∑ B ∈ (loops f).erase A, ∑ C₀ ∈ ((loops f).erase A).erase B, F A B C₀

theorem triAll_eq (f : Perm α) (F : Trifun α) :
    triAll f F = ∑ t : Trio α, if Three f t.1 t.2.1 t.2.2 then F t.1 t.2.1 t.2.2 else 0 := by
  rw [Fintype.sum_prod_type]
  have he (A : Finset α) : ∑ t : Finset α × Finset α,
      (if Three f A t.1 t.2 then F A t.1 t.2 else 0) =
      if A ∈ loops f then ∑ B ∈ (loops f).erase A, ∑ C₀ ∈ ((loops f).erase A).erase B,
        F A B C₀ else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases ha : A ∈ loops f
    swap
    · rw [ite_eq_right ha]
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right fun h => ha h.a
    rw [ite_eq_left ha]
    refine (sum_subset (subset_univ ((loops f).erase A)) (f := fun B => ∑ C₀ : Finset α,
      if Three f A B C₀ then F A B C₀ else 0) ?_).symm.trans ?_
    · intro B _ hn
      exact sum_eq_zero fun _ _ => ite_eq_right fun h => hn (mem_erase.mpr ⟨h.ab.symm,h.b⟩)
    refine sum_congr rfl fun B hB => ?_
    obtain ⟨hn,hb⟩ := mem_erase.mp hB
    rw [← sum_filter]
    congr 1
    ext C₀
    simp only [mem_filter,mem_univ,true_and,mem_erase]
    exact ⟨fun h => ⟨h.bc.symm,h.ac.symm,h.c⟩,
      fun h => ⟨ha,hb,h.2.2,hn.symm,h.2.1.symm,h.1.symm⟩⟩
  simp_rw [he]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rfl

theorem tri_reindex (f : Perm α) (F : Finset α → Trifun α) :
    ∑ T : Finset α, triSum f T (F T) = triAll f (fun A B C₀ => F (A ∪ B ∪ C₀) A B C₀) := by
  rw [triAll_eq]
  unfold triSum
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : Three f t.1 t.2.1 t.2.2
  · simp [atThree,ht]
  simp [atThree,ht]

theorem pair_swap (f : Perm α) (F : Bifun α) :
    pairAll f (fun A B => F B A) = pairAll f F := by
  have hh (A : Finset α) : (loops f).erase A = (loops f).filter (fun B => A ≠ B) := by
    ext B
    rw [mem_erase,mem_filter,and_comm,ne_comm]
  simp only [pairAll,hh,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => if_congr ne_comm rfl rfl

theorem pair_congr {F G : Bifun α} (h : ∀ A B, A ∈ loops f → B ∈ loops f → A ≠ B →
    F A B = G A B) : pairAll f F = pairAll f G := by
  exact sum_congr rfl fun A ha => sum_congr rfl fun B hb =>
    h A B ha (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm

theorem three_of_erase (ha : A ∈ loops f) (hb : B ∈ (loops f).erase A)
    (hc : C₀ ∈ ((loops f).erase A).erase B) : Three f A B C₀ := by
  obtain ⟨h₁,hh⟩ := mem_erase.mp hb
  obtain ⟨h₂,hc⟩ := mem_erase.mp hc
  obtain ⟨h₃,hc⟩ := mem_erase.mp hc
  exact ⟨ha,hh,hc,h₁.symm,h₃.symm,h₂.symm⟩

end Mott.Wind.Probe
