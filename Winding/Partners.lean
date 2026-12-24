module

public import Winding.Marked

/-! # Exact restriction to pairs whose union admits a single circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {B : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

/-- Operational form of the irreducible-pair condition for the two-cycle identity.
Every setting of the finite fair circuit has positive probability. -/
def partners (f : Perm α) (e : α) :=
  ((loops f).erase (loop f e)).filter fun A => loop f e ∪ A ∈ possible D e

def cost (d : α → ℝ) (A : Finset α) : ℝ := (∑ z ∈ A, d z)^2

def self (d : α → ℝ) (f : Perm α) := ∑ A ∈ loops f, cost d A

omit [Fintype α] in
theorem cost_nonneg (d : α → ℝ) (A : Finset α) : 0 ≤ cost d A := sq_nonneg _

theorem self_nonneg (d : α → ℝ) (f : Perm α) : 0 ≤ self d f :=
  sum_nonneg fun _ _ => cost_nonneg _ _

theorem disjoint_of_other {A : Finset α} (ha : A ∈ (loops f).erase (loop f e)) :
    Disjoint A (loop f e) := by
  obtain ⟨hn,ha⟩ := mem_erase.mp ha
  exact disjoint_left.mpr fun z hz he =>
    hn ((identify ha hz).symm.trans (identify (listed f e) he))

theorem pair_sum (d : α → ℝ) (f : Perm α) (e : α) :
    ∑ B ∈ possible D e, pairCost f B e d = ∑ A ∈ partners D f e, cost d A := by
  have hd (A : Finset α) (ha : A ∈ (loops f).erase (loop f e)) :
      (loop f e ∪ A) \ loop f e = A := by
    ext z
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨.inr h,disjoint_left.mp (disjoint_of_other ha) h⟩⟩
  unfold pairCost
  rw [← sum_filter]
  refine sum_bij' (fun B _ => B \ loop f e) (fun A _ => loop f e ∪ A) ?_ ?_ ?_ ?_ ?_
  · intro B hb
    obtain ⟨hb,ht⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,ht.2⟩,?_⟩
    · intro he
      have hh : e ∈ B \ loop f e := he.symm ▸ own _ _
      exact (mem_sdiff.mp hh).2 (own _ _)
    rwa [union_sdiff_of_subset ht.1]
  · intro A ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hp,subset_union_left,by rw [hd A ha]; exact (mem_erase.mp ha).2⟩
  · intro B hb
    exact union_sdiff_of_subset (mem_filter.mp hb).2.1
  · intro A ha; exact hd A (mem_filter.mp ha).1
  exact fun _ _ => rfl

theorem marked_pairs (hb : D.Built) (e : α) (d : α → ℝ) :
    (fair ι).law.eval (markedEnergy D d e) =
      2 * (fair ι).law.eval (fun c => ∑ A ∈ partners D (D.run c) e, cost d A) := by
  rw [marked_sum D hb]
  exact congrArg (2 * ·) (Weighted.eval_congr _ fun a _ => pair_sum _ _ _ _)

theorem marked_bound (hb : D.Built) (e : α) (d : α → ℝ) :
    (fair ι).law.eval (markedEnergy D d e) ≤
      2 * (fair ι).law.eval (fun c => self d (D.run c)) := by
  rw [marked_pairs D hb]
  refine mul_le_mul_of_nonneg_left (Weighted.eval_mono _ fun c _ =>
    sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => cost_nonneg _ _)) zero_le_two
  exact (filter_subset _ _).trans (erase_subset _ _)

end Mott.Wind
