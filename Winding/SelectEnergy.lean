module

public import Winding.Partners
public import Specification
public import Mott.Slice

/-! # Testing the marked energy by the number of initial labels in its support -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι] {p : ℕ}
  {f : Perm α} {σ : Wiring p} {u : Fin p ↪ α} {ξ : ℝ}

/-- A test on the wire set itself can be retained on the two-loop side. -/
theorem marked_select (D : Switches ι α) (hb : D.Built) (e : α) (d : α → ℝ)
    (F : Finset α → Prop) :
    (fair ι).law.eval (fun c => if F (loop (D.run c) e) then markedEnergy D d e c else 0) =
      2 * (fair ι).law.eval (fun c =>
        ∑ B ∈ (possible D e).filter F, pairCost (D.run c) B e d) := by
  let g := fun B : Finset α => energy D B e (centered B e d)
  have hx (a : Toss ι) :
      (if F (loop (D.run a) e) then markedEnergy D d e a else 0) =
      ∑ B ∈ (possible D e).filter F, g B * flag (loop (D.run a) e = B) := by
    have hi : loop (D.run a) e ∈ possible D e := mem_image_of_mem _ (mem_univ a)
    simp [flag,mul_ite,hi,markedEnergy,g]
  conv_lhs => rw [Weighted.eval_congr _ (fun a _ => hx a)]
  rw [Weighted.eval_sum,Weighted.eval_sum,mul_sum]
  refine sum_congr rfl fun B hB => ?_
  obtain ⟨a,_,ha⟩ := mem_image.mp (mem_filter.mp hB).1
  rw [Weighted.eval_mul,mul_comm]
  exact marked_identity D hb ha d

def sectionLabels (u : Fin p ↪ α) (B : Finset α) := univ.filter (fun a => u a ∈ B)

theorem section_orbit (h : SectionOf f σ u) (a : Fin p) :
    sectionLabels u (loop f (u a)) = orbit σ a := by
  ext b
  simp [sectionLabels,orbit,h a b]

theorem section_small (h : SectionOf f σ u) (hx : 0 ≤ ξ) (hn : ¬giant ξ σ)
    {B : Finset α} (hb : B ∈ loops f) :
    ((sectionLabels u B).card:ℝ) ≤ ξ * p := by
  by_cases he : (sectionLabels u B).Nonempty
  · obtain ⟨a,ha⟩ := he
    rw [← identify hb (mem_filter.mp ha).2,section_orbit h]
    exact le_of_not_gt (fun ht => hn ⟨_,mem_image_of_mem _ (mem_univ a),ht⟩)
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  positivity

theorem huge_twin (h : SectionOf f σ u) (hx : 0 ≤ ξ)
    {B : Finset α} {e : α} (hb : Twin f B e)
    (hc : 2*ξ*p < ((sectionLabels u B).card:ℝ)) : giant ξ σ := by
  by_contra hn
  have he : sectionLabels u B =
      sectionLabels u (loop f e) ∪ sectionLabels u (B \ loop f e) := by
    conv_lhs => rw [← union_sdiff_of_subset hb.1]
    ext b
    simp only [sectionLabels,mem_union,mem_filter,mem_univ,true_and]
  rw [he] at hc
  have hs := Nat.cast_le (α := ℝ) |>.mpr (card_union_le (sectionLabels u (loop f e))
    (sectionLabels u (B \ loop f e)))
  rw [Nat.cast_add] at hs
  linarith only [hc,hs,section_small h hx hn (listed f e),section_small h hx hn hb.2]

/-- The large cycle may be either member of the pair. The squared
winding is charged only to the partner of the marked cycle. -/
theorem section_energy (D : Switches ι α) (hb : D.Built) (a : Fin p) (d : α → ℝ)
    (τ : Toss ι → Wiring p) (hs : ∀ c, SectionOf (D.run c) (τ c) u) (hx : 0 ≤ ξ) :
    (fair ι).law.eval (fun c => if 2*ξ*p < ((orbit (τ c) a).card:ℝ) then
      markedEnergy D d (u a) c else 0) ≤
      2 * (fair ι).law.eval (fun c => flag (giant ξ (τ c)) * self d (D.run c)) := by
  let F (B : Finset α) := 2*ξ*p < ((sectionLabels u B).card:ℝ)
  simp_rw [← show ∀ c, sectionLabels u (loop (D.run c) (u a)) = orbit (τ c) a from
    fun c => section_orbit (hs c) a]
  rw [marked_select D hb (u a) d F]
  refine mul_le_mul_of_nonneg_left (Weighted.eval_mono _ fun c _ => ?_) zero_le_two
  by_cases hg : giant ξ (τ c)
  · rw [flag_one hg,one_mul]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun B _ _ => show 0 ≤ pairCost (D.run c) B (u a) d from ?_)).trans ?_
    · unfold pairCost
      split <;> positivity
    rw [pair_sum]
    exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (erase_subset _ _))
      (fun _ _ _ => cost_nonneg _ _)
  rw [flag_zero hg,zero_mul]
  exact le_of_eq (sum_eq_zero fun B hB => ite_eq_right
    (fun ht => hg (huge_twin (hs c) hx ht (mem_filter.mp hB).2)))

end Mott.Wind
