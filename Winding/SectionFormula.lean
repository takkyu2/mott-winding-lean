module

public import Winding.ClosedKernel

/-! # Normalized two-cycle energy identity and the closed transition matrix -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {A B S : Finset α} {q d : α → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

omit [Fintype α] [Fintype ι] in
theorem closed_range (hc : closes D B c) : B.image (D.run c) = B := by
  refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ (D.run c).injective).ge
  rintro _ h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact hc z hz

omit [Fintype α] [Fintype ι] in
theorem single_hit (hc : closes D B c) (hy : y ∈ B) :
    ∑ x ∈ B, flag (D.run c x = y) = 1 := by
  rw [← sum_image (f := fun z => flag (z = y)) (D.run c).injective.injOn,closed_range D hc]
  simp [flag,hy]

omit [Fintype α] in
theorem conditional_kernel (hc : closes D B c) :
    (∀ x y, 0 ≤ closedKernel D B x y) ∧
    (∀ x ∈ B, ∑ y ∈ B, closedKernel D B x y = 1) ∧
    ∀ y ∈ B, ∑ x ∈ B, closedKernel D B x y = 1 := by
  have hh := fair_event_pos.mpr (show ∃ a, closes D B a from ⟨c,hc⟩)
  rw [Weighted.event_flag] at hh
  refine ⟨fun x y => div_nonneg ((fair ι).law.event_nonneg _) hh.le,?_,?_⟩
  · intro x hx
    simp only [closedKernel,← sum_div,Weighted.event_flag]
    rw [div_eq_one_iff_eq hh.ne',← Weighted.eval_sum _ B (fun y a => flag (closes D B a ∧ D.run a x = y))]
    refine Weighted.eval_congr _ fun a _ => ?_
    by_cases ha : closes D B a
    · simp [flag,ha,ha x hx]
    simp [flag,ha]
  intro y hy
  simp only [closedKernel,← sum_div,Weighted.event_flag]
  rw [div_eq_one_iff_eq hh.ne',← Weighted.eval_sum _ B (fun x a => flag (closes D B a ∧ D.run a x = y))]
  refine Weighted.eval_congr _ fun a _ => ?_
  by_cases ha : closes D B a
  · simp only [ha,true_and,flag_one trivial]
    exact single_hit D ha hy
  simp [flag,ha]

theorem w34_normalized (hb : D.Built) (E : Finset α) (he : E.Nonempty) (d : α → ℝ) :
    let N := (E.card:ℝ)
    let W := (fair ι).law.eval (sectionEnergy D E d) / N
    W = (2/N) * (fair ι).law.eval (fun c => ∑ A ∈ loops (D.run c),
        ((E ∩ A).card : ℝ) * ∑ B ∈ (loops (D.run c)).erase A
          with irreducibleOn D (A ∪ B), cost d B) ∧
    W ≤ 2 * (fair ι).law.eval (fun c => ∑ A ∈ loops (D.run c),
        (1 - ((E ∩ A).card:ℝ) / N) * cost d A) ∧
    W ≤ 2 * (fair ι).law.eval (fun c => self d (D.run c)) := by
  have hp : 0 < (E.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
  dsimp only
  refine ⟨?_,(div_le_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · rw [w34 D hb]; ring
  · refine (section_le D hb E d).trans_eq ?_
    rw [mul_assoc,mul_comm _ (E.card:ℝ),← Weighted.eval_mul _ (E.card:ℝ)]
    refine congrArg (2 * ·) (Weighted.eval_congr _ fun c _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    field_simp
  rw [mul_comm]
  exact section_bound D hb E d

end Mott.Wind
