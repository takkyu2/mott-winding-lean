module

public import Winding.ScoreSquare
public import Winding.BoundedField

/-! # Integrating a bilinear test over the cycle containing a specified pin -/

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

variable (R : Finset α → ι → ℝ) (G : Finset α → Finset (Finset α) → ℝ)

variable (m : Bifun α)

variable (ρ d : α → ℝ) (e : α)

theorem participant_sum (f : Perm α) (G : Finset α → α → ℝ) :
    ∑ A ∈ loops f, ∑ x ∈ A, G A x = ∑ x, G (loop f x) x := by
  have hh (A : Finset α) (ha : A ∈ loops f) :
      ∑ x ∈ A, G A x = ∑ x, if loop f x = A then G A x else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact pin_loop f x ha
  rw [sum_congr rfl hh,sum_comm]
  exact sum_congr rfl fun x _ => by rw [sum_ite_eq,ite_eq_left (listed _ _)]

theorem mass_sum (f : Perm α) (F : Finset α → ℝ) :
    ∑ A ∈ loops f, netCharge ρ A * F A = ∑ x, ρ x * F (loop f x) := by
  simp only [netCharge,sum_mul]
  exact participant_sum f (fun A x => ρ x * F A)

theorem partner_index (f : Perm α) (F : Bifun α) :
    ∑ B ∈ (loops f).erase (loop f e), F (loop f e ∪ B) B =
      ∑ T : Finset α, if Twin f T e then F T (T \ loop f e) else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun B _ => loop f e ∪ B) (fun T _ => T \ loop f e)
    ?_ ?_ ?_ ?_ ?_
  · intro B hb
    exact mem_filter.mpr ⟨mem_univ _,subset_union_left,by
      rw [sdiff_ab (disjoint_of_other hb).symm]; exact (mem_erase.mp hb).2⟩
  · intro T ht
    obtain ⟨_,h⟩ := mem_filter.mp ht
    refine mem_erase.mpr ⟨fun he => ?_,h.2⟩
    have hx := he.symm ▸ own f e
    exact (mem_sdiff.mp hx).2 (own _ _)
  · exact fun B hb => sdiff_ab (disjoint_of_other hb).symm
  · exact fun T ht => union_sdiff_of_subset (mem_filter.mp ht).2.1
  intro B hb
  rw [sdiff_ab (disjoint_of_other hb).symm]

def powerIn (A : Finset α) := ∑ j ∈ gates D A, R A j * rooted D d e A j

theorem partner_bilinear (hb : D.Built) :
    (fair ι).law.eval (fun a => ∑ B ∈ (loops (D.run a)).erase (loop (D.run a) e),
      bridge D (R (loop (D.run a) e ∪ B)) B (loop (D.run a) e) * netCharge d B) =
    (fair ι).law.eval (fun a => powerIn D R d e (loop (D.run a) e)) := by
  let F : Bifun α := fun T B => flow D T (R T) B * netCharge d B
  have he (f : Perm α) : ∑ B ∈ (loops f).erase (loop f e),
      bridge D (R (loop f e ∪ B)) B (loop f e) * netCharge d B =
      ∑ T : Finset α, if Twin f T e then F T (T \ loop f e) else 0 := by
    rw [← partner_index e f F]
    refine sum_congr rfl fun B hb => ?_
    rw [← bridge_flow D _ (disjoint_of_other hb),union_comm B (loop f e)]
  have hs (f : Perm α) : powerIn D R d e (loop f e) =
      ∑ T, flag (loop f e = T) * powerIn D R d e T := by
    simp [flag,ite_mul]
  simp_rw [he,hs]
  rw [Weighted.eval_sum _ univ (fun T a => if Twin (D.run a) T e then F T (T \ loop (D.run a) e) else 0),
    Weighted.eval_sum _ univ (fun T a => flag (loop (D.run a) e = T) * powerIn D R d e T)]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : ∃ c, loop (D.run c) e = T
  · obtain ⟨c,hc⟩ := ht
    rw [Weighted.eval_right,← Weighted.event_flag]
    exact pinned_dual D hb hc d (R T)
  refine Weighted.eval_congr _ fun a _ => ?_
  rw [flag_zero (fun h => ht ⟨a,h⟩),zero_mul]
  split
  next hx =>
    change flow D T (R T) (T \ loop (D.run a) e) * netCharge d (off D T e a) = _
    rw [impossible_zero D (R T) hx ht,zero_mul]
  rfl

end Mott.Wind.Probe
