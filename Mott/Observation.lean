module

public import Mott.Traffic
public import Mott.Lottery

/-! # Every directed bond occurs and every path is short in a finite observation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}


def Seen (w : List (Chime L)) := ∀ e : Edge L, some e ∈ w

def Inspected (a : ℕ) (w : List (Chime L)) := Slow w (256*a) ∧ Seen w

theorem absent (hp : Full P ρ) (n : ℕ) (e : Edge L) :
    (P.words n).event (fun w => some e ∉ w) ≤ Real.exp (-(n:ℝ)*ρ) := by
  have ht : P.law.eval (fun c => flag (¬c = some e)) = 1-ρ := by
    rw [← Weighted.event_flag,P.law.event_compl,P.total,one_mark hp]
  induction n with
  | zero => simp [Weighted.event_flag,flag]
  | succ n ih =>
    have he (c : Chime L) (w) :
        flag (some e ∉ c::w) = flag (¬c = some e) * flag (some e ∉ w) := by
      by_cases h : c = some e
      · subst c; simp [flag]
      simp [flag,h,Ne.symm h]
    rw [Weighted.event_flag,PM.words_cons]
    simp only [he,Weighted.eval_mul,Weighted.eval_right,ht]
    rw [← Weighted.event_flag]
    rw [Nat.cast_succ,show -((n:ℝ)+1)*ρ = -ρ + (-(n:ℝ))*ρ by ring,Real.exp_add]
    have hnn := (P.words n).event_nonneg (fun w => some e ∉ w)
    refine mul_le_mul (by linarith [Real.add_one_le_exp (-ρ)]) ih hnn (Real.exp_pos _).le

theorem unseen (hp : Full P ρ) (n : ℕ) :
    (P.words n).event (fun w => ¬Seen w) ≤
      6 * ((L^3:ℕ):ℝ) * Real.exp (-(n:ℝ)*ρ) := by
  refine ((P.words n).event_union univ (fun e w => some e ∉ w) ?_).trans ?_
  · intro w _ h
    unfold Seen at h; push Not at h
    obtain ⟨e,he⟩ := h
    exact ⟨e,mem_univ _,he⟩
  refine (sum_le_sum (fun e _ => absent hp n e)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,edge_card,Nat.cast_mul,Nat.cast_ofNat]

structure Pace (b : ℕ) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  minimum : 1/32 ≤ b * ρ
  maximum : b * ρ ≤ 2

variable {b : ℕ}

theorem slow_prob (ht : Pace b ρ) (hp : EdgeBound P ρ) (a : ℕ) :
    (P.words (a*b)).event (fun w => ¬Slow w (256*a)) ≤
      ((L^3:ℕ):ℝ) * Real.exp (-(a:ℝ)) := by
  refine (speed ht.nonneg hp _ _).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have ha : 0 ≤ (a:ℝ) := by positivity
  linarith only [ha,mul_le_mul_of_nonneg_left ht.maximum ha]

theorem observed (ht : Pace b ρ) (hp : Full P ρ) (a : ℕ) :
    (P.words (a*b)).event (fun w => ¬Inspected a w) ≤
      7 * ((L^3:ℕ):ℝ) * Real.exp (-(a:ℝ)/32) := by
  refine ((P.words _).event_mono (B := fun w => ¬Slow w (256*a) ∨ ¬Seen w)
    (fun w _ h => not_and_or.mp h)).trans (((P.words _).event_or _ _).trans ?_)
  have ha : 0 ≤ (a:ℝ) := by positivity
  have h₁ := slow_prob ht (P := P) (fun e => (hp e).le) a
  have h₂ := unseen hp (a*b)
  have he₁ := Real.exp_le_exp.mpr (show -(a:ℝ) ≤ -(a:ℝ)/32 by linarith)
  have he₂ := Real.exp_le_exp.mpr (show -((a*b:ℕ):ℝ)*ρ ≤ -(a:ℝ)/32 by
    rw [Nat.cast_mul]; linarith only [mul_le_mul_of_nonneg_left ht.minimum ha])
  refine (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg _)))
    (h₂.trans (mul_le_mul_of_nonneg_left he₂ (by positivity)))).trans_eq ?_
  ring

end Chime
end Mott
