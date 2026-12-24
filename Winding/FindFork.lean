module

public import Winding.GateFork

/-! # Reconstructing the unique centre of a pair of joining switches -/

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

theorem gate_pair (hb : D.Built) (h : T ∈ loops (D.run (turn i a))) (hi : i ∈ gates D T) :
    ∃ A B, A ∈ loops (D.run a) ∧ B ∈ loops (D.run a) ∧ A ≠ B ∧ T = A ∪ B ∧ Meets D i A B := by
  have hs := cut_apart D hb h hi
  rw [turn_twice] at hs
  have hspan := span_flip D a i
  rw [span_whole D h hi] at hspan
  refine ⟨_,_,listed _ (D.left i),listed _ (D.right i),?_,hspan,.inl ⟨own _ _,own _ _⟩⟩
  intro he
  exact hs (mem_loop.mp (by rw [he]; exact own _ _))

theorem inner_branch (hu : A ∈ loops (D.run a)) (hv : B ∈ loops (D.run a)) (hn : A ≠ B)
    (hj : j ∈ gates D (A ∪ B)) (ht : A ∪ B ∉ loops (D.run (turn j a))) :
    j ∈ gates D A ∨ j ∈ gates D B := by
  obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
  rcases mem_union.mp hl with hl|hl <;> rcases mem_union.mp hr with hr|hr
  · exact .inl ((mem_gates D).mpr ⟨hl,hr⟩)
  · exact False.elim (ht (contact_join D hu hv hn (.inl ⟨hl,hr⟩)))
  · exact False.elim (ht (contact_join D hu hv hn (.inr ⟨hr,hl⟩)))
  exact .inr ((mem_gates D).mpr ⟨hl,hr⟩)

theorem inside_fork (hb : D.Built) (hu : A ∈ loops (D.run (turn j a)))
    (hv : B ∈ loops (D.run (turn j a))) (hn : A ≠ B) (hi : Meets D i A B)
    (hj : j ∈ gates D A) :
    ∃ P C₀, Three (D.run a) P B C₀ ∧ A = P ∪ C₀ ∧ Meets D i P B ∧ Meets D j P C₀ := by
  obtain ⟨P,C₀,hp,hc,hne,ht,hj'⟩ := gate_pair D hb hu hj
  have hd := distinct_loops hu hv hn
  obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
  have hm := avoids_turn D hv (disjoint_left.mp hd hl) (disjoint_left.mp hd hr)
  rw [turn_twice] at hm
  rw [ht] at hd hi
  obtain ⟨hdp,hdc⟩ := disjoint_union_left.mp hd
  have h3 : Three (D.run a) P B C₀ :=
    ⟨hp,hm,hc,different_of_disjoint hp hdp,hne,different_of_disjoint hm hdc.symm⟩
  have h4 : Three (D.run a) C₀ B P := ⟨hc,hm,hp,h3.bc.symm,h3.ac.symm,h3.ab.symm⟩
  have ht' : A = C₀ ∪ P := ht.trans (union_comm _ _)
  rcases hi with ⟨hi,hr⟩|⟨hi,hr⟩ <;> rcases mem_union.mp hi with h|h
  · exact ⟨P,C₀,h3,ht,.inl ⟨h,hr⟩,hj'⟩
  · exact ⟨C₀,P,h4,ht',.inl ⟨h,hr⟩,meets_symm D hj'⟩
  · exact ⟨P,C₀,h3,ht,.inr ⟨h,hr⟩,hj'⟩
  exact ⟨C₀,P,h4,ht',.inr ⟨h,hr⟩,meets_symm D hj'⟩

theorem fork_exists (hb : D.Built) (hi : i ∈ gates D T) (hj : j ∈ gates D T)
    (hn : T ∉ loops (D.run a)) (ht : T ∈ loops (D.run (turn i (turn j a)))) :
    ∃ A B C₀, Three (D.run a) A B C₀ ∧ T = A ∪ B ∪ C₀ ∧ Meets D i A B ∧ Meets D j A C₀ := by
  obtain ⟨P,Q,hp,hq,hne,hs,h⟩ := gate_pair D hb ht hi
  rw [hs] at hj hn ⊢
  have hn' : P ∪ Q ∉ loops (D.run (turn j (turn j a))) := by simpa using hn
  rcases inner_branch D hp hq hne hj hn' with hm|hm
  · obtain ⟨A,C₀,h₁,h₂,h₃,h₄⟩ := inside_fork D hb hp hq hne h hm
    refine ⟨A,Q,C₀,h₁,?_,h₃,h₄⟩
    rw [h₂,union_right_comm]
  obtain ⟨A,C₀,h₁,h₂,h₃,h₄⟩ := inside_fork D hb hq hp hne.symm (meets_symm D h) hm
  refine ⟨A,P,C₀,h₁,?_,h₃,h₄⟩
  rw [union_comm P Q,h₂,union_right_comm]

end Mott.Wind.Probe
