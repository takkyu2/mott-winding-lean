module

public import Mott.Schedule

/-! # A hole, a doubly occupied site and the choice of returning slot -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} {z : Film S K n m}


structure Trip (S : Type) (n m : ℕ) where
  x : S
  y : S
  a : Stamp n m
  b : Stamp n m
  k : ℕ
  deriving DecidableEq

namespace Trip
variable {P Q : Trip S n m}

def inside (P : Trip S n m) (t : Stamp n m) : Prop :=
  serial P.a < serial t ∧ serial t ≤ serial P.b

def count (P : Trip S n m) (t : Stamp n m) (v : S) : ℕ :=
  if P.inside t then if P.x = v then 0 else if P.y = v then 2 else 1 else 1

def first (P : Trip S n m) : Jump S n m := (P.a,P.x,0,P.y)

def last (P : Trip S n m) : Jump S n m := (P.b,P.y,P.k,P.x)

def marks (P : Trip S n m) : Finset (Jump S n m) := {P.first,P.last}

structure Valid (P : Trip S n m) : Prop where
  diff : P.x ≠ P.y
  order : serial P.a ≤ serial P.b
  slot : P.k < P.count P.b P.y

def Fits (P : Trip S n m) (z : Film S K n m) : Prop :=
  Closed z ∧ initial z = (fun _ => 1) ∧ schedule z = P.marks

omit [Fintype S] in
@[simp] theorem count_a (P : Trip S n m) (v : S) : P.count P.a v = 1 := by
  simp [count,inside]

omit [Fintype S] in
@[simp] theorem count_zero (P : Trip S n m) (v : S) : P.count (0,0) v = 1 := by
  simp [count,inside]

omit [Fintype S] in
theorem count_le (P : Trip S n m) (t : Stamp n m) (v : S) : P.count t v ≤ 2 := by
  unfold count; split_ifs <;> decide

omit [Fintype S] [DecidableEq S] in
theorem first_ne (hd : P.x ≠ P.y) : P.first ≠ P.last :=
  fun he => hd (congrArg priorFrom he)

omit [Fintype S] in
theorem count_balance (hd : P.x ≠ P.y) (ho : serial P.a ≤ serial P.b)
    (t : Stamp n m) (v : S) :
    P.count t v + ((if serial P.a < serial t ∧ P.x = v then 1 else 0) +
      (if serial P.b < serial t ∧ P.y = v then 1 else 0)) =
    1 + ((if serial P.a < serial t ∧ P.y = v then 1 else 0) +
      (if serial P.b < serial t ∧ P.x = v then 1 else 0)) := by
  unfold count inside
  split_ifs <;> grind

theorem Fits.input_at (hz : P.Fits z) (hd : P.x ≠ P.y) (ho : serial P.a ≤ serial P.b)
    (t : Stamp n m) (v : S) :
    input (atTime z t) v = P.count t v := by
  have hh := prefix_balance hz.1 t v
  simp only [hz.2.1,prefixCount,hz.2.2,marks,sum_pair (first_ne hd)] at hh
  exact Nat.add_right_cancel (hh.trans (count_balance hd ho t v).symm)

theorem Fits.unique {u : Film S K n m} (hz : P.Fits z) (hu : P.Fits u) : z = u :=
  closed_ext hz.1 hu.1 (hz.2.2.trans hu.2.2.symm) (hz.2.1.trans hu.2.1.symm)

omit [Fintype S] in
theorem ext_marks (hp : serial P.a < serial P.b) (hq : serial Q.a ≤ serial Q.b)
    (hd : P.x ≠ P.y) (he : P.marks = Q.marks) : P = Q := by
  have h₀ : P.first ∈ Q.marks := by rw [← he]; exact mem_insert_self _ _
  have h₁ : P.last ∈ Q.marks := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
  simp only [marks,mem_insert,mem_singleton] at h₀ h₁
  have hs : P.first = Q.first ∧ P.last = Q.last := by
    rcases h₀ with e|e <;> rcases h₁ with f|f
    · exact (first_ne hd (e.trans f.symm)).elim
    · exact ⟨e,f⟩
    · have ha : P.a = Q.b := congrArg Prod.fst e
      have hb : P.b = Q.a := congrArg Prod.fst f
      rw [ha,hb] at hp
      omega
    · exact (first_ne hd (e.trans f.symm)).elim
  cases P; cases Q
  simp only [first,last,Prod.mk.injEq] at hs
  grind

theorem extract (hz : Closed z) (hi : initial z = fun _ => 1)
    (hm : (moving z).card = 2) : ∃ P : Trip S n m, P.Valid ∧ P.Fits z := by
  obtain ⟨e,f,hn,he,ho,ha,hb⟩ := two_order hz hm
  have hd : fromSite e ≠ fromSite f := by
    rw [← ha]; exact Ne.symm (mem_moving.mp (by rw [he]; simp))
  let P : Trip S n m := ⟨fromSite e,fromSite f,e.1,f.1,f.2.2.val⟩
  have h₀ : e.2.2.val = 0 := by
    have hh := timeline hz e.1 (fromSite e)
    have ht : ¬serial f.1 < serial e.1 := not_lt.mpr ho
    simp only [earlier,he,sum_pair hn,lt_self_iff_false,ht,false_and,ite_false,add_zero,hi]
      at hh
    have hk : e.2.2.val < input (atTime z e.1) (fromSite e) := e.2.2.isLt
    omega
  have hfit : P.Fits z := by
    refine ⟨hz,hi,?_⟩
    simp only [schedule,he,image_insert,image_singleton,codeLeg,h₀,ha,hb]
    rfl
  refine ⟨P,⟨hd,ho,?_⟩,hfit⟩
  rw [← hfit.input_at hd ho]
  exact f.2.2.isLt

end Trip
end Mott
