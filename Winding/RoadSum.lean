module

public import Winding.RoadMotion
public import Winding.SectionGain

/-! # L¹ bookkeeping for a sum of local contributions -/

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


def charge (C M V : ℝ) (R : Finset α → ι → ℝ) :=
  (∃ b : ι → ℝ, (∀ T j, |R T j| ≤ b j) ∧ (∀ j, b j ≤ C) ∧ ∑ j, b j ≤ M) ∧ Changes R V

omit [Fintype X] in
theorem charge.add {R R' : Finset α → ι → ℝ} {C M V : ℝ} (h : charge C M V R)
    (h' : charge C M V R') : charge (2*C) (2*M) (2*V) (R+R') := by
  obtain ⟨⟨b,hb,hc,hm⟩,hv⟩ := h
  obtain ⟨⟨b',hb',hc',hm'⟩,hv'⟩ := h'
  rw [two_mul,two_mul,two_mul]
  refine ⟨⟨fun j => b j + b' j,fun A j =>
    (abs_add_le _ _).trans (add_le_add (hb A j) (hb' A j)),
    fun j => add_le_add (hc j) (hc' j),?_⟩,?_⟩
  · rw [sum_add_distrib]; exact add_le_add hm hm'
  intro f A ha
  refine le_trans ?_ (add_le_add (hv f A ha) (hv' f A ha))
  rw [← sum_add_distrib]
  refine sum_le_sum fun B _ => ?_
  rw [oscillation,oscillation,oscillation,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.add_apply]
  rw [show R A j + R' A j - (R (A∪B) j + R' (A∪B) j) =
    R A j - R (A∪B) j + (R' A j - R' (A∪B) j) by ring]
  exact abs_add_le _ _

def localSum (S : Finset Y) (E : Y → Finset α → ι → ℝ) (A : Finset α) (j : ι) :=
  ∑ y ∈ S, E y A j

omit [Fintype α] in
theorem osc_sum (S : Finset Y) (E : Y → Finset α → ι → ℝ) (A B : Finset α) :
    oscillation (localSum S E) A B ≤ ∑ y ∈ S, oscillation (E y) A B := by
  unfold oscillation localSum
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

omit [Fintype α] [Fintype ι] in
theorem multiply_one {a b c u v w z d : ℝ} (hu : 0 ≤ u)
    (hy : |w-z| ≤ d) (hz : |c| ≤ C) :
    |u*(a-b)*c - v*(w-z)*J| ≤
      |u-v| * d * |J| + (u*(|a-w| + |b-z|)*C + u*d*|c-J|) := by
  have hi : |a-b-(w-z)| ≤ |a-w| + |b-z| := by
    rw [show a-b-(w-z) = (a-w) - (b-z) by ring]
    exact abs_sub _ _
  have he : u*(a-b)*c - v*(w-z)*J =
      (u-v)*(w-z)*J + (u*(a-b-(w-z))*c + u*(w-z)*(c-J)) := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) (abs_nonneg _)
  · rw [abs_mul,abs_mul,abs_of_nonneg hu]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hi hu) hz (abs_nonneg _)
      (mul_nonneg hu (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [abs_mul,abs_mul,abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hu) (abs_nonneg _)

omit [Fintype α] [Fintype ι] in
theorem inject_sum (hi : Set.InjOn l S) (P : X → ℝ) (hp : ∀ x, 0 ≤ P x) :
    ∑ i ∈ S, P (l i) ≤ ∑ x, P x := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hp _)

end Mott.Wind.Road
