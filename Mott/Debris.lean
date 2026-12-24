module

public import Mott.Proposal
public import Mott.Light

/-! # Exponential cost when one exceptional component spoils several tests -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w v : Ω → ℝ} {D E : Finset V} {A T : Finset Ω} {p q : Ω} {x : V}
  {a b δ : ℝ}

variable {ι : Type} {I : Finset ι} {R : ι → Finset Ω}

def marksAt (I : Finset ι) (R : ι → Finset Ω) (p : Ω) :=
  ∑ i ∈ I, mark (R i) p

def trouble (I : Finset ι) (R : ι → Finset Ω) (A : Finset Ω) :=
  ∑ p ∈ A, marksAt I R p

omit [Fintype Ω] [DecidableEq Ω] in
theorem marks_nonneg (I : Finset ι) (R : ι → Finset Ω) (p : Ω) : 0 ≤ marksAt I R p :=
  sum_nonneg fun _ _ => mark_nonneg _ _

omit [Fintype Ω] in
theorem marked_or_zero (I : Finset ι) (R : ι → Finset Ω) (p : Ω) :
    marksAt I R p = 0 ∨ 1 ≤ marksAt I R p := by
  by_cases h : ∃ i ∈ I, p ∈ R i
  · obtain ⟨i,hi,hp⟩ := h
    right
    have ht := single_le_sum (f := fun i => mark (R i) p)
      (fun _ _ => mark_nonneg _ _) hi
    rw [mark,flag_one hp] at ht
    exact ht
  exact Or.inl (sum_eq_zero fun i hi => flag_zero fun hp => h ⟨i,hi,hp⟩)

omit [Fintype Ω] [DecidableEq Ω] in
theorem trouble_eq (I : Finset ι) (R : ι → Finset Ω) (A : Finset Ω) :
    trouble I R A = ∑ i ∈ I, count (R i) A := by
  unfold trouble marksAt count
  exact sum_comm

omit [Fintype Ω] [DecidableEq Ω] in
theorem count_hit {A B : Finset Ω} (h : ∃ p ∈ A, p ∈ B) : 1 ≤ count B A := by
  obtain ⟨p,hp,hb⟩ := h
  have he := single_le_sum (f := mark B) (fun p _ => mark_nonneg _ p) hp
  rwa [mark,flag_one hb] at he

def markedRate (w : Ω → ℝ) (I : Finset ι) (R : ι → Finset Ω) (a : ℝ) (p : Ω) :=
  w p * Real.exp (a * marksAt I R p)

theorem rate_mass (w : Ω → ℝ) (D : Finset V) (I : Finset ι) (R : ι → Finset Ω) (a : ℝ) :
    F.massOn w D (fun A => Real.exp (a * trouble I R A)) =
      F.partition (markedRate w I R a) D := by
  simp only [massOn,trouble,mul_sum,Real.exp_sum,partition,markedRate,prod_mul_distrib]

omit [DecidableEq V] [Fintype Ω] in
theorem rate_le (hw : ∀ p, 0 ≤ w p)
    (hp : a * marksAt I R p ≤ a + F.size p) :
    markedRate w I R a p - w p ≤
      ∑ i ∈ I, Real.exp a * (w p * Real.exp (F.size p) * mark (R i) p) := by
  simp only [← mul_sum,← mul_assoc]
  rw [mul_assoc (Real.exp a) (w p)]
  change markedRate w I R a p - w p ≤
    Real.exp a * (w p * Real.exp (F.size p)) * marksAt I R p
  rcases marked_or_zero I R p with he|he
  · simp [markedRate,he]
  rw [mul_left_comm (Real.exp a),← Real.exp_add]
  exact (sub_le_self _ (hw p)).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp)
    (hw p)).trans (le_mul_of_one_le_right (mul_nonneg (hw p) (Real.exp_pos _).le) he))

theorem trouble_bound (hw : ∀ p, 0 ≤ w p) (ha : 0 ≤ a)
    (hs : ∀ p ∈ F.objects D, a * marksAt I R p ≤ a + F.size p)
    (hc : ∀ i ∈ I, Real.exp a * ∑ p ∈ R i, w p * Real.exp (F.size p) ≤ b) :
    F.massOn w D (fun A => Real.exp (a * trouble I R A)) ≤
      Real.exp (I.card * b) * F.partition w D := by
  have he (p) : w p ≤ markedRate w I R a p :=
    le_mul_of_one_le_right (hw p) (Real.one_le_exp_iff.mpr
      (mul_nonneg ha (marks_nonneg _ _ _)))
  rw [F.rate_mass]
  refine (F.larger_partition hw he (Subset.refl _) (fun _ hp hn => (hn hp).elim)).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (F.partition_pos hw _).le
  calc
    _ ≤ ∑ p ∈ F.objects D, ∑ i ∈ I,
          Real.exp a * (w p * Real.exp (F.size p) * mark (R i) p) :=
      sum_le_sum fun p hp => F.rate_le hw (hs p hp)
    _ ≤ ∑ _i ∈ I, b := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (hc i hi)
      have hh : ∀ p, w p * Real.exp (F.size p) * mark (R i) p =
          if p ∈ R i then w p * Real.exp (F.size p) else 0 := by
        intro p; by_cases h : p ∈ R i <;> simp [mark,flag,h]
      rw [sum_congr rfl (fun p _ => hh p),← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
        fun p _ _ => mul_nonneg (hw p) (Real.exp_pos _).le
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Mott.Catalogue
