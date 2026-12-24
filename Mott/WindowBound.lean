module

public import Mott.Debris

/-! # Simultaneous window failures via a pair of exponential moments -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w v : Ω → ℝ} {D E : Finset V} {A T : Finset Ω} {p q : Ω} {x : V}
  {a b δ : ℝ}

variable {ι : Type} {I : Finset ι} {R C : ι → Finset Ω} {s : ℝ}
  {bad : ι → Finset Ω → Prop}

def penalty (s : ℝ) (bad : Finset Ω → Prop) (A : Finset Ω) :=
  Real.exp (s * flag (bad A))

omit [Fintype Ω] [DecidableEq Ω] in
theorem penalty_bound (hw : ∀ p, 0 ≤ w p) (bad : Finset Ω → Prop)
    (ht : Real.exp s * proposal w T (fun B => flag (bad B)) ≤ freeZ w T)
    (hc : δ * ∑ p ∈ T, w p ≤ 1) :
    proposal w T (penalty s bad) * Real.exp (δ * ∑ p ∈ T, w p) ≤
    Real.exp 2 * freeZ w T := by
  have hh : proposal w T (penalty s bad) ≤ proposal w T (fun _ => 1) +
      Real.exp s * proposal w T (fun B => flag (bad B)) := by
    rw [proposal,proposal,proposal,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    have hn : 0 ≤ ∏ p ∈ A, w p := prod_nonneg fun p _ => hw _
    by_cases he : bad A
    · rw [penalty,flag_one he,mul_one,mul_one,mul_comm (Real.exp _)]
      exact le_add_of_nonneg_left hn
    simp [penalty,flag_zero he]
  have hz := freeZ_pos hw T
  rw [proposal_one] at hh
  have he : proposal w T (penalty s bad) ≤ Real.exp 1 * freeZ w T :=
    hh.trans ((add_le_add_right ht _).trans (by
      nlinarith [Real.add_one_le_exp 1]))
  refine (mul_le_mul he (Real.exp_le_exp.mpr hc) (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le hz.le)).trans_eq ?_
  rw [mul_right_comm,← Real.exp_add,one_add_one_eq_two]

structure Windows (F : Catalogue V Ω) (D : Finset V) (w : Ω → ℝ)
    (a δ s : ℝ) (I : Finset ι) (R C : ι → Finset Ω) (bad : ι → Finset Ω → Prop) : Prop where
  pos : 0 ≤ s
  sparse : F.Sparse w a
  separated : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (R i) (R j)
  sub : ∀ i ∈ I, R i ⊆ F.objects D
  price : ∀ i ∈ I, ∀ p ∈ R i, (F.ban p).card * a ≤ δ
  loss : ∀ i ∈ I, δ * ∑ p ∈ R i, w p ≤ 1
  clock : ∀ i ∈ I, Real.exp (2*s) * proposal w (R i) (fun B => flag (bad i B)) ≤ freeZ w (R i)
  many : ∀ p ∈ F.objects D, 2*s * marksAt I C p ≤ 2*s + F.size p
  rest : ∀ i ∈ I, Real.exp (2*s) * ∑ p ∈ C i, w p * Real.exp (F.size p) ≤ 1

variable {F}

theorem Windows.moment (h : F.Windows D w a δ s I R C bad) (U : ι → Finset Ω → Prop)
    (hu : ∀ i ∈ I, ∀ A ∈ F.bags D, U i A → bad i (A ∩ R i) ∨ ∃ p ∈ A, p ∈ C i) :
    F.massOn w D (fun A => Real.exp (s * ∑ i ∈ I, flag (U i A))) ≤
      2 * Real.exp (I.card * 2) * F.partition w D := by
  have ht : F.TestFamily D w a δ (Real.exp 2) I R (fun i => penalty (2*s) (bad i)) :=
    ⟨h.separated,h.sub,h.price,fun i hi =>
      penalty_bound h.sparse.pos _ (h.clock i hi) (h.loss i hi)⟩
  have ha := ht.all h.sparse (Real.exp_pos _).le (fun _ _ => (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul] at ha
  have hb := F.trouble_bound h.sparse.pos (mul_nonneg (by norm_num) h.pos) h.many h.rest
  let g := fun A => ∏ i ∈ I, penalty (2*s) (bad i) (A ∩ R i)
  calc
    _ ≤ F.massOn w D (fun A => g A + Real.exp (2*s * trouble I C A)) := by
      refine F.massOn_le h.sparse.pos fun A hA => ?_
      let x := ∑ i ∈ I, flag (U i A)
      let y := ∑ i ∈ I, flag (bad i (A ∩ R i))
      have he : x ≤ y + trouble I C A := by
        rw [trouble_eq]
        unfold y x
        rw [← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        by_cases h₀ : U i A
        · rw [flag_one h₀]
          rcases hu i hi A hA h₀ with h₁|h₁
          · rw [flag_one h₁]; exact le_add_of_nonneg_right (count_nonneg _ _)
          exact (count_hit h₁).trans (le_add_of_nonneg_left (flag_nonneg _))
        rw [flag_zero h₀]
        exact add_nonneg (flag_nonneg _) (count_nonneg _ _)
      have hg : g A = Real.exp (2*s*y) := by
        unfold g y penalty; rw [mul_sum,Real.exp_sum]
      rw [hg]
      rcases le_total y (trouble I C A) with hy|hy
      · exact (Real.exp_le_exp.mpr (show s*x ≤ 2*s * trouble I C A by
          nlinarith [h.pos])).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      exact (Real.exp_le_exp.mpr (show s*x ≤ 2*s*y by
        nlinarith [h.pos])).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    _ ≤ _ := by
      rw [massOn_add,two_mul (Real.exp _),add_mul]
      exact add_le_add ha (hb.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) I.card]))
        (F.partition_pos h.sparse.pos _).le))

theorem Windows.simultaneous (h : F.Windows D w a δ s I R C bad)
    {U : Finset Ω → Prop}
    (hu : ∀ A ∈ F.bags D, U A → ∀ i ∈ I, bad i (A ∩ R i) ∨ ∃ p ∈ A, p ∈ C i) :
    F.massOn w D (fun A => flag (U A)) ≤
      2 * Real.exp (I.card * (2-s)) * F.partition w D := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s*I.card))
  rw [← massOn_mul]
  refine (F.massOn_le h.sparse.pos (k := fun A => Real.exp (s * ∑ _i ∈ I, flag (U A)))
    (fun A _ => ?_)).trans ((h.moment (fun _ => U) (fun i hi A hA he => hu A hA he i hi)).trans_eq ?_)
  · by_cases he : U A
    · simp [flag_one he]
    rw [flag_zero he,mul_zero]; exact (Real.exp_pos _).le
  rw [mul_left_comm (Real.exp _) (2 * _),← mul_assoc _ (Real.exp _) (F.partition w D),
    mul_assoc 2 _ (Real.exp _),← Real.exp_add,show (I.card:ℝ) * (2-s) + s*I.card = I.card*2 by ring]

end Mott.Catalogue
