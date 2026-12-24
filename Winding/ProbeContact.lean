module

public import Winding.ReplaceMean
public import Winding.LoopCoefficients

/-! # The skew charges and symmetric contact masses of a partition into cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (h : ι → ℝ)
  {C₀ E : Finset α}

def bridge (A B : Finset α) :=
  ∑ j, (flag (D.left j ∈ A) * flag (D.right j ∈ B) -
    flag (D.left j ∈ B) * flag (D.right j ∈ A)) * h j

def contact (A B : Finset α) :=
  ∑ j, (flag (D.left j ∈ A) * flag (D.right j ∈ B) +
    flag (D.left j ∈ B) * flag (D.right j ∈ A)) * h j ^ 2 / 2

omit [Fintype α] in
theorem bridge_swap (A B : Finset α) : bridge D h B A = -bridge D h A B := by
  unfold bridge
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

omit [Fintype α] in
theorem bridge_self (A : Finset α) : bridge D h A A = 0 := by
  simp [bridge]

omit [Fintype α] in
theorem bridge_flow (hd : Disjoint A B) :
    flow D (A ∪ B) h A = bridge D h A B := by
  rw [flow,gates,sum_filter,bridge]
  refine sum_congr rfl fun j _ => ?_
  have hl : D.left j ∈ A → D.left j ∉ B := fun h => disjoint_left.mp hd h
  have hr : D.right j ∈ A → D.right j ∉ B := fun h => disjoint_left.mp hd h
  by_cases hx : D.left j ∈ A <;> by_cases hy : D.right j ∈ A
  · simp [signAt,flag,hx,hy,hl hx,hr hy]
  · simp [signAt,flag,hx,hy]
  · simp [signAt,flag,hx,hy]; split <;> simp
  simp [signAt,flag,hx,hy]

omit [Fintype α] in
theorem contact_swap (A B : Finset α) : contact D h B A = contact D h A B :=
  sum_congr rfl fun j _ => by ring

omit [Fintype α] in
theorem contact_pos (A B : Finset α) : 0 ≤ contact D h A B :=
  sum_nonneg fun j _ => by
    simp only [flag]
    split_ifs <;> positivity

omit [Fintype α] in
theorem contact_self (A : Finset α) : contact D h A A = halfNorm D h A := by
  rw [contact,halfNorm,gates,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hl : D.left j ∈ A <;> by_cases hr : D.right j ∈ A <;>
    simp [flag,hl,hr]; ring

theorem partition_flag (f : Perm α) (x : α) :
    ∑ A ∈ loops f, flag (x ∈ A) = 1 := by
  rw [sum_eq_single_of_mem (loop f x) (listed _ _),flag_one (own _ _)]
  intro A ha hn
  exact flag_zero fun hx => hn (identify ha hx).symm

theorem gates_all : gates D univ = univ := by ext; simp

theorem bridge_row (f : Perm α) (A : Finset α) :
    ∑ B ∈ loops f, bridge D h A B = netCharge (signed D univ h) A := by
  rw [netCharge,signed_sum,flow,gates_all]
  unfold bridge
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_mul,partition_flag,partition_flag,
    mul_one,one_mul,signAt]

theorem half_row (hb : D.Built) (A : Finset α) :
    halfMass (signed D univ h) A =
      ∑ j, (flag (D.left j ∈ A) + flag (D.right j ∈ A)) * h j ^ 2 / 2 := by
  let t := fun x => if x ∈ A then signed D univ h x ^ 2 else 0
  have he : ∑ x ∈ A, signed D univ h x ^ 2 = ∑ x, t x := by
    simp [t]
  have hz (x : α) (hl : ∀ i, x ≠ D.left i) (hr : ∀ i, x ≠ D.right i) :
      t x = 0 := by simp [t,signed_other D univ h hl hr]
  rw [halfMass,he,← sum_inputs D hb t hz,sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [t,signed_left D hb,signed_right D hb,gates_all,mem_univ,ite_true,flag]
  split_ifs <;> ring

theorem contact_row (hb : D.Built) (f : Perm α) (A : Finset α) :
    ∑ B ∈ loops f, contact D h A B = halfMass (signed D univ h) A := by
  rw [half_row D h hb]
  unfold contact
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_div,← sum_mul,sum_add_distrib,← mul_sum,← sum_mul,
    partition_flag,partition_flag,mul_one,one_mul]

end Mott.Wind.Probe
