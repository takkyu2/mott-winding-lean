module

public import Winding.Blind
public import Mott.Uniform

/-! # Choosing one common finite family of labels for the whole law -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind

variable {p : ℕ} {f g : Wiring p} {i j x y a b : Fin p} {E : Finset (Fin p)}

variable {Ω : Type} {t : ℕ} {δ : ℝ}

theorem below_average {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
    ∃ i, g i ≤ (unif α).eval g := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ g univ_nonempty
  exact ⟨i,(unif α).eval_lower (unif_total _) hi⟩

variable [NeZero p]

theorem blind_insert (ht : δ*p ≤ t)
    (E : Finset (Fin p)) (f : Wiring p) (i : Fin p) :
    (unif (Fin p)).eval (fun j => flag (blind (insert j E) f t i)) ≤
      (1-δ)*flag (blind E f t i) := by
  by_cases h : blind E f t i
  · have he (j) : blind (insert j E) f t i ↔ j ∉ ahead f t i := by
      simp [blind,h.1,h.2]
    simp only [he,flag_one h,mul_one]
    rw [unif_eval,Fintype.card_fin,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p))]
    have ha : ∑ j, flag (j ∉ ahead f t i) = ((ahead f t i)ᶜ.card:ℝ) := by
      rw [compl_eq_univ_sdiff,sdiff_eq_filter,← sum_boole]
      exact sum_congr rfl fun j _ => by by_cases h : j ∈ ahead f t i <;> simp [flag,h]
    rw [ha,card_compl,Fintype.card_fin,Nat.cast_sub
      (by simpa using card_le_univ (ahead f t i))]
    linarith only [ht,(Nat.cast_le.mpr h.1 : (t:ℝ) ≤ _)]
  have he (j) : ¬ blind (insert j E) f t i :=
    fun hh => h ⟨hh.1,hh.2.mono_left (subset_insert _ _)⟩
  simp only [flag_zero h,flag_zero (he _),Weighted.eval_const,zero_mul,mul_zero,le_refl]

def blindFraction (E : Finset (Fin p)) (t : ℕ) (f : Wiring p) :=
  (unif (Fin p)).eval fun i => flag (blind E f t i)

theorem choose_pins (Q : Weighted Ω) (hq : Q.total = 1) (π : Ω → Wiring p)
    (hδ : δ ≤ 1) (ht : δ*p ≤ t) (k : ℕ) :
    ∃ E : Finset (Fin p), E.card ≤ k ∧
      Q.eval (fun z => blindFraction E t (π z)) ≤ (1-δ)^k := by
  induction k with
  | zero =>
    refine ⟨∅,le_rfl,?_⟩
    rw [pow_zero]
    exact Q.eval_upper hq fun z _ => (unif _).eval_upper (unif_total _) fun _ _ => (flag_unit _).2
  | succ k ih =>
    obtain ⟨E,he,hh⟩ := ih
    obtain ⟨j,hj⟩ := below_average (fun j => Q.eval fun z => blindFraction (insert j E) t (π z))
    refine ⟨insert j E,(card_insert_le _ _).trans (Nat.add_le_add_right he _),hj.trans ?_⟩
    rw [Weighted.eval_swap,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hδ))
    rw [← Q.eval_mul]
    refine Q.eval_mono fun z _ => ?_
    unfold blindFraction
    rw [Weighted.eval_swap,← Weighted.eval_mul]
    exact Weighted.eval_mono _ fun i _ => blind_insert ht E _ _

end Mott.Wind
