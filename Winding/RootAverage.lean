module

public import Winding.Partners

/-! # Ordered pair form of the two-cycle energy identity, before dividing by the size of a section -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {B : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def admitted (B : Finset α) := ∃ a, B ∈ loops (D.run a)

def partnerCost (d : α → ℝ) (f : Perm α) (B : Finset α) :=
  ∑ A ∈ (loops f).erase B with admitted D (B ∪ A), cost d A

def sectionEnergy (E : Finset α) (d : α → ℝ) (c : Toss ι) :=
  ∑ e ∈ E, markedEnergy D d e c

theorem admitted_iff (he : e ∈ B) : admitted D B ↔ B ∈ possible D e := by
  constructor
  · rintro ⟨a,ha⟩
    exact mem_image.mpr ⟨a,mem_univ _,identify ha he⟩
  intro h
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact ⟨a,listed _ _⟩

theorem partner_eq (d : α → ℝ) (f : Perm α) (e : α) :
    ∑ A ∈ partners D f e, cost d A = partnerCost D d f (loop f e) := by
  unfold partners partnerCost
  refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
  exact (admitted_iff D (mem_union_left A (own f e))).symm

theorem by_loop (E : Finset α) (f : Perm α) (g : Finset α → ℝ) :
    ∑ e ∈ E, g (loop f e) = ∑ B ∈ loops f, ((E ∩ B).card : ℝ) * g B := by
  have hm : ∀ e ∈ E, loop f e ∈ loops f := fun e _ => listed f e
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun B hb => ?_
  have hv : E.filter (fun z => loop f z = B) = E ∩ B := by
    ext z
    simp only [mem_filter,mem_inter]
    exact and_congr_right fun _ => ⟨fun h => h ▸ own _ _,identify hb⟩
  rw [sum_congr (s₂ := E.filter (fun z => loop f z = B)) (g := fun _ => g B) rfl
    (fun z hz => congrArg g (mem_filter.mp hz).2),hv,sum_const,nsmul_eq_mul]

theorem section_identity (hb : D.Built) (E : Finset α) (d : α → ℝ) :
    (fair ι).law.eval (sectionEnergy D E d) =
      2 * (fair ι).law.eval (fun c => ∑ B ∈ loops (D.run c),
        ((E ∩ B).card : ℝ) * partnerCost D d (D.run c) B) := by
  unfold sectionEnergy
  rw [Weighted.eval_sum]
  simp_rw [marked_pairs D hb,partner_eq]
  rw [← mul_sum,← Weighted.eval_sum _ E (fun e c => partnerCost D d (D.run c)
    (loop (D.run c) e))]
  exact congrArg (2 * ·) (Weighted.eval_congr _ fun _ _ => by_loop _ _ _)

theorem section_le (hb : D.Built) (E : Finset α) (d : α → ℝ) :
    (fair ι).law.eval (sectionEnergy D E d) ≤
      2 * (fair ι).law.eval (fun c => ∑ B ∈ loops (D.run c),
        ((E.card : ℝ) - (E ∩ B).card) * cost d B) := by
  unfold sectionEnergy
  rw [Weighted.eval_sum]
  simp_rw [marked_pairs D hb]
  rw [← mul_sum,← Weighted.eval_sum _ E (fun e c => ∑ A ∈ partners D (D.run c) e, cost d A)]
  refine mul_le_mul_of_nonneg_left (Weighted.eval_mono _ fun c _ => ?_) zero_le_two
  let f := D.run c
  calc
    _ ≤ ∑ e ∈ E, ∑ A ∈ loops f, if e ∈ A then (0:ℝ) else cost d A := by
      refine sum_le_sum fun e _ => ?_
      have ht : ((loops f).erase (loop f e)) = (loops f).filter (fun A => e ∉ A) := by
        ext A
        rw [mem_erase,mem_filter,and_comm]
        exact and_congr_right fun ha => not_congr
          ⟨fun h => h.symm ▸ own _ _,fun he => (identify ha he).symm⟩
      have hs : partners D f e ⊆ (loops f).erase (loop f e) := filter_subset _ _
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => cost_nonneg _ _)).trans_eq ?_
      rw [ht,sum_filter]
      simp only [ite_not]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun B _ => ?_
      have he : (E \ B).card + (E ∩ B).card = E.card := card_sdiff_add_card_inter E B
      have h' : ((E \ B).card:ℝ) + (E ∩ B).card = E.card := by exact_mod_cast he
      rw [← h',add_sub_cancel_right,← nsmul_eq_mul,← sum_const,sdiff_eq_filter,sum_filter]
      simp only [ite_not]

theorem section_bound (hb : D.Built) (E : Finset α) (d : α → ℝ) :
    (fair ι).law.eval (sectionEnergy D E d) ≤
      E.card * (2 * (fair ι).law.eval (fun c => self d (D.run c))) := by
  unfold sectionEnergy
  rw [Weighted.eval_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun e _ => marked_bound D hb e d

end Mott.Wind
