module

public import Mott.Legs
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Conservation through any prefix of a closed film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} {z : Film S K n m}


def serial (t : Stamp n m) : ℕ := (finProdFinEquiv t).val

theorem serial_injective : Function.Injective (serial (n := n) (m := m)) :=
  fun _ _ h => finProdFinEquiv.injective (Fin.ext h)

@[simp] theorem serial_zero : serial (n := n) (m := m) (0,0) = 0 := by
  simp [serial,finProdFinEquiv]

theorem serial_val (t : Stamp n m) : serial t = t.2.val + (n+1) * t.1.val := rfl

theorem serial_tick {t : Stamp n m} (h : t ≠ terminal n m) :
    serial (tick n m t) = serial t + 1 := by
  obtain ⟨j,i⟩ := t
  cases i using Fin.lastCases with
  | cast i => simp [serial_val]; omega
  | last =>
    cases j using Fin.lastCases with
    | cast j => simp [serial_val,Nat.mul_succ]; omega
    | last => exact False.elim (h rfl)

theorem layer_le_of_serial {a b : Stamp n m} (h : serial a ≤ serial b) : a.1 ≤ b.1 := by
  by_contra! hl
  have ht := Nat.mul_le_mul_left (n+1) (show b.1.val+1 ≤ a.1.val from hl)
  rw [Nat.mul_succ] at ht
  rw [serial_val,serial_val] at h
  omega

def earlier (z : Film S K n m) (t : Stamp n m) (a : LegOf z → S) (x : S) :=
  ∑ e ∈ moving z, if serial e.1 < serial t ∧ a e = x then (1:ℕ) else 0

theorem earlier_step (t : Stamp n m) (ht : t ≠ terminal n m) (a : LegOf z → S) (x : S) :
    earlier z (tick n m t) a x = earlier z t a x +
      ∑ e ∈ moving z, if e.1 = t ∧ a e = x then (1:ℕ) else 0 := by
  rw [earlier,earlier,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [serial_tick ht,← serial_injective.eq_iff (a := e.1) (b := t)]
  split_ifs <;> grind

theorem timeline (hz : Closed z) (t : Stamp n m) (x : S) :
    input (atTime z t) x + earlier z t fromSite x =
    initial z x + earlier z t toSite x := by
  refine tick_induction (A := fun u => input (atTime z u) x + earlier z u fromSite x =
    initial z x + earlier z u toSite x) ?_ ?_ t
  · simp [earlier]; rfl
  intro u hu ih
  rw [earlier_step u hu,earlier_step u hu]
  have hh := moving_step hz u x
  omega

theorem opposite (hz : Closed z) {e f : LegOf z} (hne : e ≠ f)
    (h : moving z = {e,f}) : toSite e = fromSite f := by
  have ne : toSite e ≠ fromSite e := mem_moving.mp (by rw [h]; simp)
  have he := moving_cyclic hz (toSite e)
  by_contra ha
  rw [h,sum_pair hne,sum_pair hne,ite_eq_right ne.symm,ite_eq_right (Ne.symm ha),
    ite_eq_left rfl] at he
  omega

theorem two_order (hz : Closed z) (h : (moving z).card = 2) :
    ∃ e f : LegOf z, e ≠ f ∧ moving z = {e,f} ∧ serial e.1 ≤ serial f.1 ∧
      toSite e = fromSite f ∧ toSite f = fromSite e := by
  obtain ⟨e,f,hn,he⟩ := card_eq_two.mp h
  have hf : moving z = {f,e} := he.trans (pair_comm _ _)
  have ha := opposite hz hn he
  have hb := opposite hz hn.symm hf
  rcases le_total (serial e.1) (serial f.1) with hle|hle
  · exact ⟨e,f,hn,he,hle,ha,hb⟩
  · exact ⟨f,e,hn.symm,hf,hle,hb,ha⟩

variable [NeZero K]

theorem hit_input {t : Stamp n m} {x : S} (h : input (atTime z t) x ≠ 1) :
    (t.1,x) ∈ support z :=
  mem_support.mpr (mem_active.mpr fun hc => h (hc.unit t.2).1)

theorem stationary_size (hz : Closed z) (h : moving z = ∅) (ha : (support z).Nonempty) :
    m+1 ≤ (support z).card := by
  have hu (t : Stamp n m) (x : S) : input (atTime z t) x = initial z x := by
    simpa [earlier,h] using timeline hz t x
  obtain ⟨⟨j,x⟩,hx⟩ := ha
  have hn : initial z x ≠ 1 := by
    intro he
    apply mem_active.mp (mem_support.mp hx)
    intro i
    have hout := moving_from z (j,i) x
    have hin := moving_to z (j,i) x
    simp only [h,sum_empty,atTime] at hout hin
    exact ⟨(idle_iff _ _).mpr ⟨(hu (j,i) x).trans he,(outward_zero _ _).mp hout.symm⟩,
      hin.symm⟩
  let f : Fin (m+1) ↪ Cell S m := ⟨fun a => (a,x),fun _ _ h' => congrArg Prod.fst h'⟩
  have hs : univ.map f ⊆ support z := by
    intro c hc
    obtain ⟨a,_,rfl⟩ := mem_map.mp hc
    exact hit_input (t := (a,0)) (by rw [hu]; exact hn)
  simpa using card_le_card hs

end Mott
