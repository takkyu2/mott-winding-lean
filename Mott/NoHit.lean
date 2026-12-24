module

public import Mott.Plan

/-! # A cut reached in a single scan of unrepeated bits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

open Chime
namespace Chime
variable {A : Site L → Prop} {u v : List (Ringing L)} {x : Site L}


def NoHit (N : ℕ) (A : Site L → Prop) (w : List (Ringing L)) (x : Site L) : Prop :=
  ∀ n, n ≤ w.length → N+1 ∣ n → ¬A (ride (w.take n) x)

theorem NoHit.split (h : NoHit N A (u++v) x) (hd : N+1 ∣ u.length) :
    ¬A (ride u x) ∧ NoHit N A v (ride u x) := by
  constructor
  · simpa using h u.length (by simp) hd
  intro n hn he
  have hh := h (u.length+n) (by simpa using hn) (dvd_add hd he)
  rw [List.take_length_add_append,ride_append,Perm.mul_apply] at hh
  exact hh

theorem bit_through (w : List (Chime L)) (f : Site L → ℝ) (x : Site L) :
    (bit.words w.length).eval (fun y => f (ride (w.zip y) x)) = through w f x := by
  induction w generalizing x with
  | nil => simp [through,ride]
  | cons c w ih =>
    rw [List.length_cons,PM.words_cons,through]
    have hh (v : Bool) :
        (bit.words w.length).eval (fun y => f (ride ((c::w).zip (v::y)) x)) =
          through w f (act c v x) := ih (act c v x)
    simp only [hh]
    simp only [Weighted.eval,PM.law,Fintype.sum_bool,bit,act,Bool.false_eq_true,
      ite_false,ite_true,Perm.one_apply,soft]
    ring

theorem noHit_step (N : ℕ) (A : Site L → Prop) (l r : List (Chime L))
    (hd : N+1 ∣ l.length) (x : Site L) :
    (bit.words (l++r).length).event (fun y => NoHit N A ((l++r).zip y) x) ≤
      through l (fun z => flag (¬A z) *
        (bit.words r.length).event (fun v => NoHit N A (r.zip v) z)) x := by
  rw [← bit_through,Weighted.event_flag,List.length_append,PM.words_append]
  refine Weighted.eval_mono _ fun y hy => ?_
  rw [Weighted.event_flag,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun v _ => ?_
  have h := bit.words_length hy
  rw [List.zip_append h.symm]
  by_cases he : NoHit N A (l.zip y ++ r.zip v) x
  · obtain ⟨h₁,h₂⟩ := he.split (by simp [h,hd])
    rw [flag_one he,flag_one h₁,flag_one h₂,one_mul]
  rw [flag_zero he]; exact mul_nonneg (flag_nonneg _) (flag_nonneg _)

theorem noHit_bound (A : Site L → Prop) (w : List (Chime L)) (x : Site L)
    (hd : N+1 ∣ k*b) (hl : w.length = horizon k j*b) :
    (bit.words w.length).event (fun y => NoHit N A (w.zip y) x) ≤ missed A b k j w x := by
  induction j generalizing k w x with
  | zero => rw [missed]; exact (Weighted.event_le _ _).trans_eq (bit.words_total _)
  | succ j ih =>
    rw [horizon,Nat.add_mul] at hl
    have hm : N+1 ∣ block k*b := by
      rw [block,pow_two,mul_assoc,mul_assoc]; exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right hd _) _
    have hh := noHit_step N A (w.take (block k*b)) (w.drop (block k*b))
      (by rwa [List.length_take,min_eq_left (by omega)]) x
    rw [List.take_append_drop] at hh
    rw [missed]
    refine hh.trans (through_mono (fun z => mul_le_mul_of_nonneg_left
      (ih _ z ?_ ?_) (flag_nonneg _)) _ _)
    · rw [growth,mul_assoc]; exact dvd_mul_of_dvd_right hd _
    rw [List.length_drop]; omega

theorem realized_zip (x : Fin n → Chime L) (y : Toss (Fin n)) :
    realized x y = (List.ofFn x).zip (List.ofFn y) := by
  apply List.ext_getElem (by simp [realized])
  intro i h₁ h₂; simp [realized]

theorem noHit_realized (A : Site L → Prop) (q : Fin (horizon k j*b) → Chime L) (x : Site L)
    (hd : N+1 ∣ k*b) :
    (fair _).law.event (fun y => NoHit N A (realized q y) x) ≤
      missed A b k j (List.ofFn q) x := by
  have hh := noHit_bound A (List.ofFn q) x hd List.length_ofFn
  simp only [List.length_ofFn,Weighted.event_flag,PM.words_eval,bit_rows] at hh
  simp only [Weighted.event_flag,realized_zip]
  exact hh

end Chime
end Mott
