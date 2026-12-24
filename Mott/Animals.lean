module

public import Mott.Neighborhood
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Direct enumeration bound by visiting potential roots
The bound is geometric and does not require a chosen spanning tree. -/

@[expose] public section
noncomputable section

open Classical Finset
namespace Mott.Vicinity
variable {V : Type} [DecidableEq V] (G : Vicinity V) {q : ℝ} {d : ℕ}

def rootedSum (q : ℝ) (D R : Finset V) : ℝ :=
  ∑ A ∈ D.powerset, if G.Rooted A R then q ^ A.card else 0

theorem rooted_step (hq : 0 ≤ q) {D : Finset V} (R : Finset V) (v : V) (hv : v ∉ D) :
    G.rootedSum q (insert v D) R ≤ G.rootedSum q D (R.erase v) +
      q * G.rootedSum q D (R.erase v ∪ G.hood v) := by
  unfold rootedSum
  rw [sum_powerset_insert hv, mul_sum]
  apply add_le_add
  · refine sum_le_sum fun A hA => ?_
    have he : v ∉ A := fun e => hv (mem_powerset.mp hA e)
    by_cases h : G.Rooted A R
    · simp [h, G.rooted_erase h he]
    · rw [ite_eq_right h]
      split <;> positivity
  · refine sum_le_sum fun A hA => ?_
    have he : v ∉ A := fun e => hv (mem_powerset.mp hA e)
    by_cases h : G.Rooted (insert v A) R
    · have hc := G.rooted_next h v
      rw [erase_insert he] at hc
      rw [ite_eq_left h, ite_eq_left hc, card_insert_of_notMem he, pow_succ']
    · rw [ite_eq_right h]
      split <;> positivity

theorem rooted_bound (hd : ∀ x, (G.hood x).card ≤ d) (hq : 0 ≤ q)
    (he : (1 + 2 * q) ^ d ≤ 2) (D R : Finset V) :
    G.rootedSum q D R ≤ (1 + 2 * q) ^ R.card := by
  have hu : 1 ≤ 1 + 2 * q := by linarith
  induction D using Finset.strongInductionOn generalizing R with
  | _ D ih =>
    by_cases hex : ∃ v ∈ D, v ∈ R
    · obtain ⟨v,hv,hr⟩ := hex
      have hs := erase_ssubset hv
      have hh := G.rooted_step hq R v (notMem_erase v D)
      rw [insert_erase hv] at hh
      refine hh.trans ?_
      have hc := (card_union_le (R.erase v) (G.hood v)).trans
        (Nat.add_le_add_left (hd v) _)
      have hstep := (ih _ hs (R.erase v ∪ G.hood v)).trans (pow_le_pow_right₀ hu hc)
      rw [pow_add] at hstep
      refine (add_le_add (ih _ hs _) (mul_le_mul_of_nonneg_left hstep hq)).trans ?_
      have hr' := card_erase_add_one hr
      rw [← hr', pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left he
        (show 0 ≤ q * (1 + 2 * q) ^ (R.erase v).card by positivity)]
    · apply le_trans _ (one_le_pow₀ hu)
      unfold rootedSum
      rw [sum_eq_single ∅]
      · split <;> simp
      · intro A hA hn
        apply ite_eq_right
        intro h
        have hs : A ⊆ ∅ := h ∅ (by simp [Sealed]) (fun y hy hy' =>
          (hex ⟨y,mem_powerset.mp hA hy,hy'⟩).elim)
        exact hn (subset_empty.mp hs)
      · simp

theorem connected_bound (hd : ∀ x, (G.hood x).card ≤ d) (hq : 0 ≤ q)
    (he : (1 + 2 * q) ^ d ≤ 2) (D : Finset V) (x : V) :
    (∑ A ∈ D.powerset, if x ∈ A ∧ G.Connected A then q ^ A.card else 0) ≤ 2 * q := by
  have hb := G.rooted_bound hd hq he D {x}
  rw [card_singleton, pow_one] at hb
  let f := fun A : Finset V => if x ∈ A ∧ G.Connected A then q ^ A.card else 0
  have h : ∑ A ∈ D.powerset, (f A + if A = ∅ then 1 else 0) ≤ G.rootedSum q D {x} := by
    refine sum_le_sum fun A _ => ?_
    by_cases ha : A = ∅
    · subst A
      have h0 : G.Rooted ∅ {x} := fun B _ _ => empty_subset B
      simp [f, h0]
    rw [ite_eq_right ha, add_zero]
    dsimp [f]
    split
    · rename_i hc
      rw [ite_eq_left (hc.2.2 x hc.1)]
    · split <;> positivity
  rw [sum_add_distrib, sum_ite_eq'] at h
  simp only [mem_powerset, empty_subset, ite_true] at h
  change (∑ A ∈ D.powerset, f A) ≤ _
  linarith

end Mott.Vicinity
