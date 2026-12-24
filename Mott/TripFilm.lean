module

public import Mott.Trip

/-! # Every admissible two-hop mark gives a closed film of capacity at least two -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} {z : Film S K n m}

namespace Trip
variable {P Q : Trip S n m}


theorem serial_last (t : Stamp n m) : serial t ≤ serial (terminal n m) := by
  rw [serial_val,serial_val,terminal]
  exact Nat.add_le_add (Nat.le_of_lt_succ t.2.isLt)
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ t.1.isLt))

omit [Fintype S] [DecidableEq S] in
theorem inside_tick (P : Trip S n m) (t : Stamp n m) :
    P.inside (tick n m t) ↔ serial P.a ≤ serial t ∧ serial t < serial P.b := by
  by_cases ht : t = terminal n m
  · rw [ht]
    simp [terminal,inside]
    exact fun _ => serial_last P.b
  rw [inside,serial_tick ht]
  omega

omit [Fintype S] in
theorem Valid.step (hp : P.Valid) (t : Stamp n m) (v : S) :
    P.count (tick n m t) v + ((if P.a = t ∧ P.x = v then 1 else 0) +
      (if P.b = t ∧ P.y = v then 1 else 0)) =
    P.count t v + ((if P.a = t ∧ P.y = v then 1 else 0) +
      (if P.b = t ∧ P.x = v then 1 else 0)) := by
  have ho := hp.order
  have hd := hp.diff
  simp only [count,inside_tick]
  by_cases hx : P.x = v
  · subst v
    simp only [inside,← serial_injective.eq_iff (a := P.a) (b := t),
      ← serial_injective.eq_iff (a := P.b) (b := t),hd.symm,ite_true,ite_false,
      and_true,and_false,add_zero,zero_add]
    split_ifs <;> omega
  by_cases hy : P.y = v
  · simp only [inside,← serial_injective.eq_iff (a := P.a) (b := t),
      ← serial_injective.eq_iff (a := P.b) (b := t),hx,hy,ite_true,ite_false,
      and_true,and_false,add_zero,zero_add]
    split_ifs <;> omega
  simp [hx,hy]

def sendTo (P : Trip S n m) (t : Stamp n m) (x : S) (j : ℕ) : S :=
  if t = P.a ∧ x = P.x ∧ j = 0 then P.y else
    if t = P.b ∧ x = P.y ∧ j = P.k then P.x else x

def film (P : Trip S n m) (hk : 2 ≤ K) : Film S K n m := fun a b v =>
  ⟨⟨P.count (a,b) v,Nat.lt_succ_of_le ((count_le _ _ _).trans hk)⟩,
   fun j => P.sendTo (a,b) v j.val⟩

omit [Fintype S] in
@[simp] theorem film_input (P : Trip S n m) (hk : 2 ≤ K) (t : Stamp n m) (v : S) :
    input (atTime (P.film hk) t) v = P.count t v := rfl

theorem film_marks (hp : P.Valid) (hk : 2 ≤ K) : schedule (P.film hk) = P.marks := by
  ext ⟨t,x,i,y⟩
  rw [mem_schedule,marks,mem_insert,mem_singleton,first,last]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hn,hi,he⟩
    change P.sendTo t x i = y at he
    unfold sendTo at he
    split_ifs at he <;> grind
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)
    · refine ⟨hp.diff.symm,by rw [film_input,count_a]; decide,?_⟩
      change P.sendTo _ _ _ = _
      simp [sendTo]
    · refine ⟨hp.diff,hp.slot,?_⟩
      change P.sendTo _ _ _ = _
      simp [sendTo,hp.diff.symm]

theorem film_fits (hp : P.Valid) (hk : 2 ≤ K) : P.Fits (P.film hk) := by
  have he := film_marks hp hk
  refine ⟨closed_of_tick ?_,funext fun x => P.count_zero x,he⟩
  intro t
  funext v
  have hh := step_check (z := P.film hk) t v
  rw [he,marks,sum_pair (first_ne hp.diff),sum_pair (first_ne hp.diff)] at hh
  exact Nat.add_right_cancel (hh.trans (hp.step t v).symm)

theorem Fits.eq_film (hz : P.Fits z) (hp : P.Valid) (hk : 2 ≤ K) :
    z = P.film hk := hz.unique (film_fits hp hk)

theorem film_card (hp : P.Valid) (hk : 2 ≤ K) : (moving (P.film hk)).card = 2 := by
  rw [← schedule_card,film_marks hp hk,marks,card_pair (first_ne hp.diff)]

theorem film_inj (hk : 2 ≤ K) (hp : P.Valid) (hq : Q.Valid) (ht : serial P.a < serial P.b)
    (he : P.film hk = Q.film hk) : P = Q :=
  ext_marks ht hq.order hp.diff (by rw [← film_marks hp hk,he,film_marks hq hk])

end Trip
end Mott
