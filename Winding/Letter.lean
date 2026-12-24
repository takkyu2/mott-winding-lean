module

public import Winding.TimeStatement

/-! # Group the coefficient of each power of physical time by its real hop sequence -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L n : ℕ} {r B β U t a d s C K b q : ℝ}

@[simp] theorem steps_nil (w : Word L 0) : steps w = [] := by simp [steps]

@[simp] theorem steps_stay (v : Word L n) :
    steps (Fin.cons none v) = steps v := by
  simp [steps]

@[simp] theorem steps_hop (e : Hop L) (v : Word L n) :
    steps (Fin.cons (some e) v) = e :: steps v := by
  simp [steps]

theorem endpoint_steps (x : Named L) (w : Word L n) :
    endpoint x (steps w) = finish x w := by
  induction n generalizing x with
  | zero => simp [endpoint]
  | succ n ih =>
    obtain ⟨⟨e,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).surjective w
    rw [Fin.consEquiv_apply,finish_cons,← ih]
    cases e <;> simp [advance,endpoint,updateLabel]

theorem legal_steps (x : Named L) (w : Word L n) (h : weight r B x w ≠ 0) :
    legal x (steps w) := by
  induction n generalizing x with
  | zero => simp [legal]
  | succ n ih =>
    obtain ⟨⟨e,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).surjective w
    simp only [Fin.consEquiv_apply,weight_cons,ne_eq,mul_eq_zero,not_or] at h
    rw [Fin.consEquiv_apply]
    cases e with
    | none => rw [steps_stay]; exact ih _ v h.2
    | some e =>
      rw [steps_hop,legal]
      exact ⟨by by_contra hn; exact h.1 (by simp [rate,hn]),ih _ v h.2⟩

def coeff (U t : ℝ) (x : Named L) (v : List (Hop L)) (n : ℕ) :=
  ∑ w : Word L n, if steps w = v then weight (t/U) U x w else 0

theorem coeff_zero (U t : ℝ) (x : Named L) (v : List (Hop L)) :
    coeff U t x v 0 = if v = [] then 1 else 0 := by
  simp [coeff,eq_comm]

theorem coeff_empty (U t : ℝ) (x : Named L) (n : ℕ) :
    coeff U t x [] (n+1) = stay U x * coeff U t x [] n := by
  unfold coeff
  rw [sum_words,Fintype.sum_option]
  simp only [steps_stay,steps_hop,weight_cons,List.cons_ne_nil,↓reduceIte,sum_const_zero,
    add_zero,rate,advance,Option.elim_none,mul_sum,mul_ite,mul_zero]

def factor (t : ℝ) (x : Named L) (e : Hop L) := if x e.2 = src e.1 then t else 0

theorem coeff_step (hu : 0 < U) (t : ℝ) (x : Named L) (e : Hop L)
    (v : List (Hop L)) (n : ℕ) :
    coeff U t x (e::v) (n+1) = stay U x * coeff U t x (e::v) n +
      factor t x e * coeff U t (updateLabel x e) v n := by
  unfold coeff
  rw [sum_words,Fintype.sum_option]
  simp only [steps_stay,steps_hop,weight_cons,List.cons.injEq,ite_and,
    rate,advance,Option.elim_none,Option.elim_some,mul_div_cancel₀ _ hu.ne']
  congr 1
  · simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_eq_single e]
  · simp only [ite_true,factor,mul_sum,mul_ite,mul_zero,updateLabel]
  · intro a _ ha; simp only [ha,↓reduceIte,sum_const_zero]
  simp

end Mott.Wind.Time
