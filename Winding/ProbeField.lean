module

public import Winding.Partners

/-! # Signed currents on the diagonals of the free switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {A T : Finset α} {e x : α} {c : Toss ι} {h : ι → ℝ}

def gates (T : Finset α) : Finset ι :=
  univ.filter (fun j => D.left j ∈ T ∧ D.right j ∈ T)

omit [Fintype α] in
@[simp] theorem mem_gates {j : ι} :
    j ∈ gates D T ↔ D.left j ∈ T ∧ D.right j ∈ T := by simp [gates]

def signAt (A : Finset α) (j : ι) : ℝ :=
  flag (D.left j ∈ A) - flag (D.right j ∈ A)

def signed (T : Finset α) (h : ι → ℝ) (x : α) : ℝ :=
  ∑ j ∈ gates D T, ((if D.left j = x then h j else 0) -
    (if D.right j = x then h j else 0))

def flow (T : Finset α) (h : ι → ℝ) (A : Finset α) :=
  ∑ j ∈ gates D T, signAt D A j * h j

omit [Fintype α] in
theorem signed_sum (T : Finset α) (h : ι → ℝ) (A : Finset α) :
    ∑ x ∈ A, signed D T h x = flow D T h A := by
  unfold signed flow
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_sub_distrib,sum_ite_eq,signAt,flag,sub_mul,ite_mul,zero_mul,one_mul]

omit [Fintype α] in
theorem signed_zero (T : Finset α) (h : ι → ℝ) :
    ∑ x ∈ T, signed D T h x = 0 := by
  rw [signed_sum]
  exact sum_eq_zero fun j hj => by
    obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
    simp [signAt,flag,hl,hr]

omit [Fintype α] in
theorem signed_left (hb : D.Built) (T : Finset α) (h : ι → ℝ) (i : ι) :
    signed D T h (D.left i) = if i ∈ gates D T then h i else 0 := by
  simp only [signed,hb.first.eq_iff,Ne.symm (hb.separate i _),ite_false,sub_zero,sum_ite_eq']

omit [Fintype α] in
theorem signed_right (hb : D.Built) (T : Finset α) (h : ι → ℝ) (i : ι) :
    signed D T h (D.right i) = if i ∈ gates D T then -h i else 0 := by
  simp only [signed,hb.second.eq_iff,hb.separate _ i,ite_false,zero_sub,sum_neg_distrib,sum_ite_eq']
  split <;> simp

omit [Fintype α] in
theorem signed_other (T : Finset α) (h : ι → ℝ)
    (hl : ∀ i, x ≠ D.left i) (hr : ∀ i, x ≠ D.right i) :
    signed D T h x = 0 :=
  sum_eq_zero fun i _ => by rw [ite_eq_right (hl i).symm,ite_eq_right (hr i).symm,sub_self]

def gap (T : Finset α) (e : α) (q : α → ℝ) (j : ι) :=
  (entering D T e q (D.left j) - entering D T e q (D.right j)) / 2

theorem energy_gaps (T : Finset α) (e : α) (q : α → ℝ) :
    energy D T e q = 2 * ∑ j ∈ gates D T, gap D T e q j ^ 2 := by
  rw [energy,gates,sum_filter,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold bill gap
  split <;> ring

theorem balanced_energy (hb : D.Built) (hc : loop (D.run c) e = T) (h : ι → ℝ) :
    energy D T e (signed D T h) = 2 * ∑ j ∈ gates D T, h j ^ 2 := by
  let q := signed D T h
  let w := field D T e q
  let v := fun z => if z ∈ T then 2 * q z * w z + q z ^ 2 else 0
  have hi : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) → v z = 0 := by
    intro z hl hr
    simp [v,q,signed_other D T h hl hr]
  have he : energy D T e q = ∑ j ∈ gates D T, (v (D.left j) + v (D.right j)) := by
    rw [energy_formula D hb hc (signed_zero D T h)]
    have hs : ∑ z ∈ T, (2 * q z * w z + q z ^ 2) = ∑ z, v z := by
      unfold v
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [hs,← sum_inputs D hb _ hi]
    refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hn
    simp [v,q,signed_left D hb,signed_right D hb,hn]
  have hzero : ∑ j ∈ gates D T, (w (D.left j) - w (D.right j))^2 = 0 := by
    have hh := sub_eq_zero.mpr ((energy_gaps D T e q).symm.trans he)
    rw [mul_sum,← sum_sub_distrib] at hh
    suffices hs : (∑ j ∈ gates D T, (w (D.left j) - w (D.right j))^2) / 2 = 0 by
      exact (div_eq_zero_iff.mp hs).resolve_right (by norm_num)
    rw [sum_div]
    refine Eq.trans (sum_congr rfl ?_) hh
    intro j hj
    obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
    have h₁ : q (D.left j) = h j := (signed_left D hb T h j).trans (ite_eq_left hj)
    have h₂ : q (D.right j) = -h j := (signed_right D hb T h j).trans (ite_eq_left hj)
    unfold v w gap entering
    rw [h₁,h₂,ite_eq_left hl,ite_eq_left hr]
    ring
  rw [energy_gaps,mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero j hj
  have hw : w (D.left j) = w (D.right j) := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  unfold w q at hw
  unfold gap entering
  rw [hw,signed_left D hb,signed_right D hb,ite_eq_left hj,ite_eq_left hj]
  ring

end Mott.Wind.Probe
