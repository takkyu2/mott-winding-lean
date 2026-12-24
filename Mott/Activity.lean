module

public import Mott.RefMass

/-! # Exact support of a layer, including a receiving endpoint in the last substep -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n : ℕ}

def outward (a : S) (z : Row S K) : ℕ :=
  ∑ j, if z.2 j = a then 0 else 1

def inward (a : S) (z : Draw S K) : ℕ :=
  ∑ b, if b = a then 0 else send (z b) a

def contacts (a : S) (z : Draw S K) : ℕ := outward a (z a) + inward a z

def jumps (z : Draw S K) : ℕ := ∑ a, outward a (z a)

def allJumps (z : Tape S K n) : ℕ := ∑ i, jumps (z i)

omit [Fintype S] in
theorem outward_zero (a : S) (z : Row S K) : outward a z = 0 ↔ ∀ j, z.2 j = a := by
  simp [outward]

omit [Fintype S] in
theorem send_zero (a : S) (z : Row S K) : send z a = 0 ↔ ∀ j, z.2 j ≠ a := by
  simp [send]

theorem inward_zero (a : S) (z : Draw S K) :
    inward a z = 0 ↔ ∀ b, b ≠ a → send (z b) a = 0 := by
  simp [inward]

theorem balance (a : S) (z : Draw S K) :
    arrive z a + outward a (z a) = input z a + inward a z := by
  have hrow : send (z a) a + outward a (z a) = input z a := by
    simp only [send, outward, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin (z a).1.val, 1 := sum_congr rfl fun j _ => by split <;> simp
      _ = _ := by simp [input]
  have harr : arrive z a = send (z a) a + inward a z := by
    rw [arrive, inward, ← add_sum_erase _ _ (mem_univ a),
      ← add_sum_erase _ (fun b => if b = a then 0 else send (z b) a) (mem_univ a)]
    rw [ite_eq_left rfl, zero_add]
    exact congrArg _ (sum_congr rfl fun b hb => (ite_eq_right (mem_erase.mp hb).1).symm)
  omega

theorem contacts_sum (z : Draw S K) : ∑ a, contacts a z = 2 * jumps z := by
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun a _ => balance a z)
  simp only [sum_add_distrib, conserve_draw, Nat.add_right_inj] at e
  unfold contacts jumps
  rw [sum_add_distrib, ← e, two_mul]

def Linked (z : Tape S K n) : Prop :=
  ∀ i : Fin n, arrive (z i.castSucc) = input (z i.succ)

variable [NeZero K]

def Clear (z : Tape S K n) (a : S) : Prop :=
  ∀ i, z i a = idle a ∧ inward a (z i) = 0

def active (z : Tape S K n) : Finset S := univ.filter fun a => ¬ Clear z a

@[simp] theorem not_active {z : Tape S K n} {a : S} : a ∉ active z ↔ Clear z a := by
  simp [active]

@[simp] theorem mem_active {z : Tape S K n} {a : S} : a ∈ active z ↔ ¬ Clear z a := by
  simp [active]

theorem Clear.no_contact {a : S} {z : Tape S K n} (hc : Clear z a) (i : Fin (n+1)) :
    contacts a (z i) = 0 := by
  rw [contacts, (hc i).2, Nat.add_zero, outward_zero]
  exact ((idle_iff _ _).mp (hc i).1).2

theorem Clear.unit {a : S} {z : Tape S K n} (hc : Clear z a) (i : Fin (n+1)) :
    input (z i) a = 1 ∧ arrive (z i) a = 1 := by
  have hu : input (z i) a = 1 := ((idle_iff _ _).mp (hc i).1).1
  have he := balance a (z i)
  have ht := hc.no_contact i
  unfold contacts at ht
  omega

theorem active_cases {z : Tape S K n} (hz : Linked z) {a : S} (ha : a ∈ active z) :
    (∀ i, input (z i) a ≠ 1) ∨ 1 ≤ ∑ i, contacts a (z i) := by
  by_cases h : (∑ i, contacts a (z i)) = 0
  · have he : ∀ i, contacts a (z i) = 0 := fun i =>
      Nat.eq_zero_of_le_zero ((single_le_sum (f := fun j => contacts a (z j))
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h)
    have hc (i : Fin (n+1)) : input (z i) a = input (z 0) a := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        rw [← hz i]
        have he' := he i.castSucc
        unfold contacts at he'
        have hb := balance a (z i.castSucc)
        omega
    left
    intro i hi
    apply mem_active.mp ha
    intro j
    have he' := he j
    unfold contacts at he'
    exact ⟨(idle_iff _ _).mpr ⟨(hc j).trans ((hc i).symm.trans hi),
      (outward_zero _ _).mp (by omega)⟩, by omega⟩
  · exact Or.inr (Nat.one_le_iff_ne_zero.mpr h)

end Mott
