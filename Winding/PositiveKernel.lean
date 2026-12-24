module

public import Winding.Slit

/-! # Twice the same-cycle indicator minus the marked count drift

The three parts of this positive kernel are a single live coordinate,
an arc (or an unmarked cycle), and an extra copy of each unmarked
cycle. Its entries are in [0,2]. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α : ℝ}
  {A B C : Weighted S}

abbrev Paint (p : ℕ) := Unit ⊕ Finset (Fin p) ⊕ Finset (Fin p)

def shade (E : Finset (Fin p)) (f : Wiring p) (i : Fin p) : Paint p → ℝ
  | .inl _ => flag (Live f E i)
  | .inr (.inl C) => flag (slitClass E f i = C)
  | .inr (.inr C) => flag (¬Live f E i) * cycleAt f i C

def score (E : Finset (Fin p)) (f : Wiring p) (i j : Fin p) :=
  2 * flag (f.SameCycle i j) - drift E f i j

omit [NeZero p] in
theorem score_eq (E : Finset (Fin p)) (f : Wiring p) (i j : Fin p) :
    score E f i j =
      flag (Live f E i)*flag (Live f E j) + flag (slit E f i j) +
      flag (¬Live f E i)*flag (¬Live f E j)*flag (f.SameCycle i j) := by
  by_cases hs : f.SameCycle i j
  · have ht : together f E i j → Live f E i := fun ⟨_,hi,_⟩ => hi.live
    by_cases hi : Live f E i
    · simp [score,drift,paired,slit,flag,hs,hi,(live_same hs).mp hi]
    norm_num [score,drift,paired,slit,flag,hs,hi,mt ht hi,mt (live_same hs).mpr hi]
  have hh : ¬together f E i j := fun ht => hs ht.same
  simp [score,drift,paired,slit,flag,hs,hh]

omit [NeZero p] in
theorem score_bounds (E : Finset (Fin p)) (f : Wiring p) (i j : Fin p) :
    0 ≤ score E f i j ∧ score E f i j ≤ flag (Live f E i) + 2*flag (slit E f i j) ∧
    score E f i j ≤ 2 := by
  rw [score_eq]
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg (flag_nonneg _) (flag_nonneg _))
      (flag_nonneg _)) (mul_nonneg (mul_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _))
  by_cases hi : Live f E i
  · rw [flag_zero (not_not.mpr hi),zero_mul,zero_mul,add_zero,flag_one hi,one_mul]
    constructor <;> linarith only [(flag_unit (Live f E j)).2,flag_unit (slit E f i j) |>.2,
      flag_nonneg (slit E f i j)]
  rw [flag_zero hi,zero_mul,zero_add,zero_add]
  have hh : flag (¬Live f E i)*flag (¬Live f E j)*flag (f.SameCycle i j) ≤
      flag (slit E f i j) := by
    by_cases hs : f.SameCycle i j
    · rw [flag_one hs,mul_one,flag_one hi,one_mul,
        flag_one (show slit E f i j from .inr ⟨hi,hs⟩)]
      exact (flag_unit _).2
    rw [flag_zero hs,mul_zero]
    exact flag_nonneg _
  constructor <;> linarith only [hh,(flag_unit (slit E f i j)).2]

omit [NeZero p] in
theorem score_gram (E : Finset (Fin p)) (f : Wiring p) (i j : Fin p) :
    ∑ C, shade E f i C * shade E f j C = score E f i j := by
  have ha : (∑ C, flag (slitClass E f i = C) * flag (slitClass E f j = C)) =
      flag (slit E f i j) := by
    rw [sum_eq_single_of_mem (slitClass E f j) (mem_univ _)]
    · rw [flag_one rfl,mul_one,slit_eq]
    exact fun C _ hn => by rw [flag_zero hn.symm,mul_zero]
  rw [score_eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,shade,mul_mul_mul_comm (flag (¬Live f E i)) _
    (flag (¬Live f E j)),← mul_sum,cycleAt_same,ha,add_assoc]

end Mott.Wind
