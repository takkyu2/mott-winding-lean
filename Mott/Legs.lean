module

public import Mott.Chart

/-! # Enumerating the non-stationary legs of a whole film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} {z : Film S K n m}


def atTime (z : Film S K n m) (t : Stamp n m) := z t.1 t.2

abbrev LegOf (z : Film S K n m) :=
  Σ t : Stamp n m, Σ x : S, Fin (atTime z t x).1.val

def fromSite (e : LegOf z) := e.2.1

def toSite (e : LegOf z) := (atTime z e.1 (fromSite e)).2 e.2.2

def moving (z : Film S K n m) := univ.filter fun e : LegOf z => toSite e ≠ fromSite e

@[simp] theorem mem_moving {e : LegOf z} : e ∈ moving z ↔ toSite e ≠ fromSite e :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem moving_count (z : Film S K n m) : (moving z).card = ∑ j, allJumps (z j) := by
  have h (e : LegOf z) :
      (if toSite e ≠ fromSite e then (1:ℕ) else 0) =
      if toSite e = fromSite e then 0 else 1 := by split <;> simp_all
  rw [show (moving z).card = ∑ _ ∈ moving z, (1:ℕ) by simp,moving,sum_filter,
    sum_congr rfl (fun e _ => h e)]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  rfl

theorem moving_from (z : Film S K n m) (t : Stamp n m) (x : S) :
    (∑ e ∈ moving z, if e.1 = t ∧ fromSite e = x then (1:ℕ) else 0) =
      outward x (atTime z t x) := by
  rw [moving,sum_filter]
  have h (e : LegOf z) : (if toSite e ≠ fromSite e then
        if e.1 = t ∧ fromSite e = x then (1:ℕ) else 0 else 0) =
      if e.1 = t then if fromSite e = x then if toSite e = fromSite e then 0 else 1
        else 0 else 0 := by split_ifs <;> simp_all
  rw [sum_congr rfl (fun e _ => h e)]
  simp only [Fintype.sum_sigma,fromSite,← ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp only [ite_true]; rfl
  exact fun y _ hy => sum_eq_zero fun k _ => ite_eq_right hy

theorem moving_to (z : Film S K n m) (t : Stamp n m) (x : S) :
    (∑ e ∈ moving z, if e.1 = t ∧ toSite e = x then (1:ℕ) else 0) = inward x (atTime z t) := by
  rw [moving,sum_filter]
  have h (e : LegOf z) : (if toSite e ≠ fromSite e then
        if e.1 = t ∧ toSite e = x then (1:ℕ) else 0 else 0) =
      if e.1 = t then if fromSite e = x then 0 else if toSite e = x then 1 else 0
        else 0 := by split_ifs <;> grind
  rw [sum_congr rfl (fun e _ => h e)]
  simp only [Fintype.sum_sigma,fromSite,← ite_sum_zero,
    sum_ite_eq',mem_univ,ite_true]
  unfold inward
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = x
  · simp only [ha,ite_true,sum_const_zero]
  rw [ite_eq_right ha,send]
  exact sum_congr rfl fun i _ => ite_eq_right ha

theorem moving_step (hz : Closed z) (t : Stamp n m) (x : S) :
    input (atTime z (tick n m t)) x +
      (∑ e ∈ moving z, if e.1 = t ∧ fromSite e = x then (1:ℕ) else 0) =
    input (atTime z t) x +
      (∑ e ∈ moving z, if e.1 = t ∧ toSite e = x then (1:ℕ) else 0) := by
  rw [moving_from,moving_to,atTime,← hz.next t]
  exact balance _ _

theorem moving_cyclic (hz : Closed z) (x : S) :
    (∑ e ∈ moving z, if fromSite e = x then (1:ℕ) else 0) =
      ∑ e ∈ moving z, if toSite e = x then (1:ℕ) else 0 := by
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun t _ => moving_step hz t x)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (tick n m)
    (fun t => input (atTime z t) x),Nat.add_left_cancel_iff,sum_comm,
    sum_comm (s := univ) (t := moving z)] at he
  simpa only [ite_and,sum_ite_eq,mem_univ,ite_true] using he

theorem no_single (hz : Closed z) : (moving z).card ≠ 1 := by
  intro he
  obtain ⟨e,h⟩ := card_eq_one.mp he
  have hn : toSite e ≠ fromSite e := mem_moving.mp (h ▸ mem_singleton_self _)
  have hh := moving_cyclic hz (fromSite e)
  rw [h,sum_singleton,sum_singleton,ite_eq_left rfl,ite_eq_right hn] at hh
  contradiction

end Mott
