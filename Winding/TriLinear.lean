module

public import Winding.InnerReindex

/-! # Linear operations on ordered triples of cycles -/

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

abbrev Trifun (α : Type) := Finset α → Finset α → Finset α → ℝ

theorem tri_congr {F G : Trifun α}
    (h : ∀ A B C₀, Three f A B C₀ → T = A ∪ B ∪ C₀ → F A B C₀ = G A B C₀) :
    triSum f T F = triSum f T G := by
  refine sum_congr rfl fun t _ => ?_
  split
  next he => exact h _ _ _ he.1 he.2
  rfl

theorem tri_mono {F G : Trifun α}
    (h : ∀ A B C₀, Three f A B C₀ → T = A ∪ B ∪ C₀ → F A B C₀ ≤ G A B C₀) :
    triSum f T F ≤ triSum f T G := by
  refine sum_le_sum fun t _ => ?_
  split
  next he => exact h _ _ _ he.1 he.2
  exact le_rfl

theorem tri_add (f : Perm α) (T : Finset α) (F G : Trifun α) :
    triSum f T (fun A B C₀ => F A B C₀ + G A B C₀) = triSum f T F + triSum f T G := by
  unfold triSum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem tri_sub (f : Perm α) (T : Finset α) (F G : Trifun α) :
    triSum f T (fun A B C₀ => F A B C₀ - G A B C₀) = triSum f T F - triSum f T G := by
  unfold triSum
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem tri_mul (f : Perm α) (T : Finset α) (r : ℝ) (F : Trifun α) :
    triSum f T (fun A B C₀ => r * F A B C₀) = r * triSum f T F := by
  simp only [triSum,mul_sum,mul_ite,mul_zero]

theorem tri_sum {κ : Type} (f : Perm α) (T : Finset α) (s : Finset κ) (F : κ → Trifun α) :
    triSum f T (fun A B C₀ => ∑ i ∈ s, F i A B C₀) = ∑ i ∈ s, triSum f T (F i) := by
  unfold triSum
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : atThree f T t <;> simp [ht]

theorem tri_swap (f : Perm α) (T : Finset α) (F : Trifun α) :
    triSum f T (fun A B C₀ => F A C₀ B) = triSum f T F := by
  let e : Perm (Trio α) := prodCongr (Equiv.refl _) (prodComm _ _)
  unfold triSum
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun t _ => ?_
  refine if_congr ?_ rfl rfl
  change (Three f t.1 t.2.1 t.2.2 ∧ T = t.1 ∪ t.2.1 ∪ t.2.2) ↔
    Three f t.1 t.2.2 t.2.1 ∧ T = t.1 ∪ t.2.2 ∪ t.2.1
  simp only [show Three f t.1 t.2.2 t.2.1 ↔ Three f t.1 t.2.1 t.2.2 from
    ⟨Three.swap,Three.swap⟩,union_right_comm t.1 t.2.2 t.2.1]

omit [Fintype α] in
theorem bridge_gates (h : ι → ℝ) (hs : A ∪ B ⊆ T) :
    ∑ j ∈ gates D T, skewAt D j A B * h j = bridge D h A B := by
  unfold bridge
  change _ = ∑ j, skewAt D j A B * h j
  refine sum_subset (subset_univ _) fun j _ hn => ?_
  have hz : ¬ Meets D j A B := by
    intro hm
    obtain ⟨hl,hr⟩ := (mem_gates D).mp (meets_gate D hm)
    exact hn ((mem_gates D).mpr ⟨hs hl,hs hr⟩)
  rw [skew_zero D hz,zero_mul]

end Mott.Wind.Probe
