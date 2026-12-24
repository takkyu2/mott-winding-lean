module

public import Winding.RoadSum

/-! # Variation of one edge coefficient, followed by row and column bounds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Road
open Probe
set_option synthInstance.maxSize 512

variable {α X : Type} [Fintype α] [Fintype X]
  {G : X → X → Prop} {q a : X → ℕ} {m n i j k : ℕ} {x y : X}
  {A T : Finset α} {f : Perm α} {u : ℕ → X}
variable {Q : Finset α → X → ℕ} {C J K : ℝ}
  {ι Y : Type} [Fintype ι] {S : Finset Y} {B : Finset α}
  {l r : Y → X} {E : Y → Finset α → ι → ℝ} {b : Y → ι → ℝ}


def product (v h k : Finset α → ℝ) (R : Finset α → ι → ℝ) (A : Finset α) (j : ι) :=
  v A * (h A - k A) * R A j

def move (h : Finset α → ℝ) (A B : Finset α) := |h A - h (A∪B)|

omit [Fintype α] in
theorem product_cost {v h k : Finset α → ℝ} {R : Finset α → ι → ℝ} {B : Finset α}
    (hu : 0 ≤ v A) (hs : v A ≤ 1)
    (hi : |h (A∪B) - k (A∪B)| ≤ (m:ℝ))
    (he : ∀ T, ∑ j, |R T j| ≤ C) :
    oscillation (product v h k R) A B ≤
      move v A B * m * C + (v A * ((move h A B + move k A B)*C) +
      m * oscillation R A B) := by
  let L := move v A B * m
  let F := move h A B + move k A B
  calc
    _ ≤ ∑ j, (L * |R (A∪B) j| +
        (v A * F * |R A j| + v A * m * |R A j - R (A∪B) j|)) :=
      sum_le_sum fun _ _ => multiply_one hu hi le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
      have hl : 0 ≤ L := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      have hf : 0 ≤ F := add_nonneg (abs_nonneg _) (abs_nonneg _)
      refine add_le_add (mul_le_mul_of_nonneg_left (he _) hl) (add_le_add ?_ ?_)
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (he _) (mul_nonneg hu hf)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) hs)
        (sum_nonneg fun _ _ => abs_nonneg _)

def bundle (S : Finset Y) (v : Finset α → ℝ) (h : Finset α → X → ℝ)
    (l r : Y → X) (E : Y → Finset α → ι → ℝ) :=
  localSum S (fun i => product v (fun T => h T (l i)) (fun T => h T (r i)) (E i))

variable {v : Finset α → ℝ} {H : Finset α → X → ℝ}

omit [Fintype α] [Fintype X] [Fintype ι] in
theorem bundle_rate (hv : ∀ A, |v A| ≤ 1)
    (he : ∀ i ∈ S, ∀ T j, |E i T j| ≤ b i j)
    (hd : ∀ i ∈ S, ∀ A, |H A (l i) - H A (r i)| ≤ m)
    (A : Finset α) (j : ι) :
    |bundle S v H l r E A j| ≤ m * ∑ i ∈ S, b i j := by
  unfold bundle localSum
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  simp only [product,abs_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (hv A)).trans (hd _ hi A))
    (he i hi _ _) (abs_nonneg _) (Nat.cast_nonneg _)

omit [Fintype X] in
theorem bundle_move (hv : ∀ A, 0 ≤ v A) (hv' : ∀ A, v A ≤ 1)
    (hcost : Fluctuates v J) (hc : 0 ≤ C)
    (hrow : ∀ i ∈ S, ∀ T, ∑ j, |E i T j| ≤ C)
    (hvar : ∀ i ∈ S, Changes (E i) C)
    (hd : ∀ i ∈ S, ∀ A, |H A (l i) - H A (r i)| ≤ m)
    (ha : A ∈ loops f) (i : Y) (hi : i ∈ S) :
    ∑ B ∈ (loops f).erase A,
      oscillation (product v (fun T => H T (l i)) (fun T => H T (r i)) (E i)) A B ≤
    J*m*C + (v A * (((∑ B ∈ (loops f).erase A, move (fun T => H T (l i)) A B) +
      ∑ B ∈ (loops f).erase A, move (fun T => H T (r i)) A B) * C) + m*C) := by
  refine (sum_le_sum fun B _ => product_cost (h := fun T => H T (l i))
    (k := fun T => H T (r i)) (B := B) (hv A) (hv' A) (hd _ hi _) (hrow i hi)).trans ?_
  simp only [sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcost f A ha) (Nat.cast_nonneg _)) hc)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hvar i hi f A ha) (Nat.cast_nonneg _)))

end Mott.Wind.Road
