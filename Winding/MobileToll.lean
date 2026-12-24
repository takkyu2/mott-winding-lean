module

public import Winding.MobileChange

/-! # Paying for frozen gates with an exterior test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
  {M S V : Finset ι} {U : Finset α} {d : ℝ}
omit [Fintype α] in
theorem common_sub (hr : Rule D J) (U C : Finset α) : J U ⊆ common D J U C :=
  subset_inter (hr.grows subset_union_left) (hr.inside U)

theorem variation_test (hb : D.Built) (ha : M ⊆ gates D U) (hk : S ⊆ M)
    {g : Toss ι → ℝ} (hg : Ignores M g) (hn : ∀ x, 0 ≤ g x)
    (p : α) (hL : 0 < L) (n : ℕ) :
    (fair ι).law.eval (fun a => Freeze.variation D q U p M S L n a * g a) ≤
      (fair ι).law.eval (fun a => Freeze.single D U p a * (Freeze.price D q U p M S L a * g a)) := by
  have hf : Ignores M (fun a => Freeze.price D q U p M S L a * g a) := by
    intro a b h
    exact congrArg₂ (· * ·) (price_free D q U p M S L a b h) (hg a b h)
  rw [← (fair ι).avg_test M _ hg,← (fair ι).avg_test M _ hf]
  refine Weighted.eval_mono _ fun a _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (variation_avg D q hb ha hk p a hL n) (hn a)

def insideWeight (ρ : α → ℝ) (δ : ℝ) (U C : Finset α) (a : Toss ι) :=
  margin D J ρ δ U C a * flag (C ∈ outside (D.run a) U)

theorem inside_free (hb : D.Built) (ρ : α → ℝ) (δ : ℝ) (U C : Finset α) :
    Ignores (common D J U C) (insideWeight D J ρ δ U C) := by
  intro a b h
  have he : Apart (J (U ∪ C)) a b := fun i hi =>
    h i (fun hm => hi (mem_inter.mp hm).1)
  have ho : Apart (gates D U) a b := fun i hi =>
    h i (fun hm => hi (mem_inter.mp hm).2)
  simp only [insideWeight,margin,circuit_free D he,outer_fixed D hb ho]

def toll (ρ : α → ℝ) (p : α) (δ L : ℝ) (a : Toss ι) (U C : Finset α) :=
  Freeze.price D q U p (common D J U C) (J U) L a * margin D J ρ δ U C a

theorem step_toll (hb : D.Built) (hr : Rule D J) (ρ : α → ℝ) (p : α)
    (δ : ℝ) (hL : 0 < L) (n : ℕ) (U C : Finset α) :
    (fair ι).law.eval (fun a =>
      correction D q J ρ p δ L n a U C * flag (C ∈ outside (D.run a) U)) ≤
    (fair ι).law.eval (fun a => Freeze.single D U p a *
      (toll D q J ρ p δ L a U C * flag (C ∈ outside (D.run a) U))) := by
  simp only [correction,toll,mul_assoc]
  exact variation_test D q hb inter_subset_right (common_sub D J hr U C)
    (inside_free D J hb ρ δ U C)
    (fun _ => mul_nonneg (mul_nonneg (sq_nonneg _) (flag_nonneg _)) (flag_nonneg _)) p hL n

end Mott.Wind.Mobile
