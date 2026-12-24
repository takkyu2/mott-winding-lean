module

public import Winding.PinObserved

/-! # Probabilities of the two sectors after one chosen split -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)
open Probe
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)
variable {i : ι} {c : Toss ι}

def cutFlag (x : α) (B : Finset α) := flag (x ∈ B)

theorem split_iff (hf : FlipAt f g x y) (hn : x ≠ y) :
    (Twin f univ x ∧ y ∈ univ \ loop f x) ↔ loop g x = univ := by
  constructor
  · rintro ⟨ht,hy⟩
    exact twin_join hf ht (own _ _) hy
  intro he
  have hy : g.SameCycle x y := mem_loop.mp (he.symm ▸ mem_univ _)
  have h := separate_flip hf.symm hn hy
  have he' := (loop_join hf h).symm.trans he
  have hh : univ \ loop f x = loop f y := by
    apply Finset.ext
    intro z
    have hz : z ∈ loop f x ∪ loop f y := he'.symm ▸ mem_univ _
    exact ⟨fun hx => (mem_union.mp hz).resolve_left (mem_sdiff.mp hx).2,
      fun hy => mem_sdiff.mpr ⟨mem_univ _,fun hx => disjoint_left.mp (loops_disjoint h) hx hy⟩⟩
  rw [Twin,hh]
  exact ⟨⟨subset_univ _,listed _ _⟩,own _ _⟩

theorem cut_mass (hb : D.Built) (i : ι) :
    twins D univ (D.left i) (cutFlag (D.right i)) = chance D univ (D.left i) := by
  let F := fun a => flag (loop (D.run a) (D.left i) = univ)
  refine Eq.trans ?_ (turn_avg i F)
  rw [twins]
  refine Weighted.eval_congr _ fun a _ => ?_
  have he := split_iff (turn_at D i a) (hb.separate _ _)
  unfold F cutFlag off
  rw [← he]
  by_cases ht : Twin (D.run a) univ (D.left i) <;> simp [ht,flag]

theorem split_transfer (hb : D.Built) (i : ι) (F : Finset α → ℝ) :
    twins D univ (D.left i) (fun B => cutFlag (D.right i) B * F B) =
      (fair ι).law.eval (fun a => if loop (D.run a) (D.left i) = univ then
        F (off D univ (D.left i) (turn i a)) else 0) := by
  rw [← turn_avg i,twins]
  refine Weighted.eval_congr _ fun a _ => ?_
  have he := split_iff (turn_at D i a) (hb.separate _ _)
  simp only [cutFlag,off,turn_twice,← he]
  by_cases ht : Twin (D.run a) univ (D.left i) <;>
    by_cases hy : D.right i ∈ univ \ loop (D.run a) (D.left i) <;>
    simp only [ht,hy,flag,ite_true,ite_false,one_mul,zero_mul,true_and,false_and]

end Mott.Wind.Pinned
