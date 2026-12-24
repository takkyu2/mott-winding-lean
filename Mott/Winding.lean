module

public import Mott.Paths

/-! # Integer winding, oriented displacement and minimal hop counts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv

namespace Mott

variable {L n : ℕ} {r β : ℝ}

/-- Signed crossing of the seam L−1 ↔ 0. -/
def across (e : Edge L) (i : Axis) : ℤ :=
  if (e.1 i).val + 1 = L then step e i else 0

def increment (e : Event L) (i : Axis) : ℤ := e.elim 0 fun p => step p.1 i

def crossing (e : Event L) (i : Axis) : ℤ := e.elim 0 fun p => across p.1 i

def winding (w : Word L n) (i : Axis) : ℤ := ∑ j, crossing (w j) i

def displacement (w : Word L n) (i : Axis) : ℤ := ∑ j, increment (w j) i

def hops (w : Word L n) : ℕ := ∑ j, if (w j).isSome then 1 else 0

def moment (x : Named L) (i : Axis) : ℤ := ∑ j, ((x j i).val : ℤ)

theorem rotate_lift (a : Fin L) :
    ((finRotate L a).val : ℤ) - a.val + (if a.val + 1 = L then (L : ℤ) else 0) = 1 := by
  cases L with
  | zero => exact a.elim0
  | succ k =>
    rw [coe_finRotate]
    split
    · subst a; simp
    · rename_i h
      have := Fin.val_lt_last h
      split <;> omega

theorem edge_lift (e : Edge L) (i : Axis) :
    ((dst e i).val : ℤ) - (src e i).val + L * across e i = step e i := by
  rcases e with ⟨x, a, b⟩
  by_cases h : a = i
  · subst a
    have ht := rotate_lift (x i)
    cases b <;> simp only [dst, src, ahead, across, step, Function.update_self, Bool.false_eq_true,
      ↓reduceIte, mul_ite, mul_zero, mul_neg, mul_one] <;> split_ifs at * <;> omega
  · cases b <;> simp [dst, src, ahead, across, step, h, Ne.symm h]

theorem moment_update (x : Named L) (j : Fin (L ^ 3)) (y : Site L) (i : Axis) :
    moment (Function.update x j y) i - moment x i =
      (y i).val - ((x j i).val : ℤ) := by
  unfold moment
  rw [← sum_sub_distrib, sum_eq_single j]
  · rw [Function.update_self]
  · intro k _ h
    rw [Function.update_of_ne h, sub_self]
  · simp

theorem step_lift (x : Named L) (e : Event L) (h : rate r β x e ≠ 0) (i : Axis) :
    moment (advance x e) i - moment x i + L * crossing e i = increment e i := by
  cases e with
  | none => simp [advance, crossing, increment]
  | some p =>
    have he : x p.2 = src p.1 := by
      by_contra hn; exact h (by simp [rate, hn])
    simp only [advance, crossing, increment, Option.elim_some, moment_update, he]
    exact edge_lift p.1 i

@[simp] theorem winding_cons (e : Event L) (w : Word L n) (i : Axis) :
    winding (Fin.cons e w) i = crossing e i + winding w i := by
  simp [winding, Fin.sum_univ_succ]

@[simp] theorem displacement_cons (e : Event L) (w : Word L n) (i : Axis) :
    displacement (Fin.cons e w) i = increment e i + displacement w i := by
  simp [displacement, Fin.sum_univ_succ]

theorem word_lift (x : Named L) (w : Word L n) (h : weight r β x w ≠ 0) (i : Axis) :
    moment (finish x w) i - moment x i + L * winding w i = displacement w i := by
  induction n generalizing x with
  | zero => simp [winding, displacement]
  | succ n ih =>
    obtain ⟨⟨e, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).surjective w
    simp only [Fin.consEquiv_apply, weight_cons, ne_eq, mul_eq_zero, not_or] at h
    simp only [Fin.consEquiv_apply, finish_cons, winding_cons, displacement_cons, mul_add]
    have hs := step_lift x e h.1 i
    have ht := ih (advance x e) v h.2
    omega

theorem moment_comp (x : Named L) (σ : Wiring (L ^ 3)) (i : Axis) :
    moment (x ∘ σ) i = moment x i := Equiv.sum_comp σ fun j => ((x j i).val : ℤ)

/-- On every positive-mass history, the total lifted displacement is L times
the integer winding, even when some sites carry multiple particles. -/
theorem winding_eq (h : History L n) (hh : mass r β h ≠ 0) (i : Axis) :
    displacement h.2.2 i = L * winding h.2.2 i := by
  have hc : finish h.2.1 h.2.2 = h.2.1 ∘ h.1 := by
    by_contra hn; exact hh (by simp [mass, raw, hn])
  have hw : weight r β h.2.1 h.2.2 ≠ 0 := by
    intro hw; exact hh (by simp [mass, raw, hw])
  rw [← word_lift _ _ hw, hc, moment_comp, sub_self, zero_add]

theorem increment_count (e : Event L) :
    ∑ i, (increment e i).natAbs = if e.isSome then 1 else 0 := by
  cases e with
  | none => simp [increment]
  | some p =>
    simp only [increment, Option.elim_some, Option.isSome_some, ↓reduceIte]
    rw [sum_eq_single p.1.2.1]
    · simp [step]; split <;> simp
    · intro i _ hi
      simp [step, Ne.symm hi]
    · simp

theorem displacement_bound (w : Word L n) :
    ∑ i, (displacement w i).natAbs ≤ hops w := by
  calc
    _ ≤ ∑ i, ∑ j, (increment (w j) i).natAbs := by
      apply sum_le_sum
      intro i _
      unfold displacement
      generalize (univ : Finset (Fin n)) = t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih =>
        rw [sum_insert hj, sum_insert hj]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    _ = _ := by rw [sum_comm]; simp_rw [increment_count]; rfl

theorem hops_le (w : Word L n) : hops w ≤ n := by
  apply le_trans (b := ∑ _ : Fin n, 1)
  · exact sum_le_sum fun _ _ => by split <;> decide
  · simp

theorem winding_bound (h : History L n) (hh : mass r β h ≠ 0) (i : Axis) :
    L * (winding h.2.2 i).natAbs ≤ hops h.2.2 := by
  have hi := (single_le_sum (f := fun i => (displacement h.2.2 i).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (displacement_bound h.2.2)
  rw [winding_eq h hh, Int.natAbs_mul, Int.natAbs_natCast] at hi
  exact hi

theorem winding_requires_length (h : History L n) (hh : mass r β h ≠ 0) (i : Axis)
    (hw : winding h.2.2 i ≠ 0) : L ≤ hops h.2.2 :=
  (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hw)).trans (winding_bound h hh i)

theorem circle_min_le (a b : Fin L) (k : ℤ) :
    min (Nat.dist a.val b.val) (L - Nat.dist a.val b.val) ≤
      ((a.val : ℤ) - b.val + L * k).natAbs := by
  unfold Nat.dist
  rcases lt_trichotomy k 0 with h | h | h
  · have h' : (L : ℤ) * k ≤ -(L : ℤ) := by
      simpa using mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg L)
    omega
  · subst k; rw [mul_zero]; omega
  · have h' : (L : ℤ) ≤ L * k := by
      simpa using mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg L)
    omega

/-- A b†_a b_b insertion at the cut forces at least dist(a,b) ordinary hops. -/
theorem insertion_requires_length (a b : Site L) (x : Named L) (w : Word L n)
    (σ : Wiring (L ^ 3)) (j : Fin (L ^ 3)) (hw : weight r β x w ≠ 0)
    (hs : finish x w j = b) (hf : Function.update (finish x w) j a = x ∘ σ) :
    separation a b ≤ hops w := by
  refine le_trans ?_ (displacement_bound w)
  apply sum_le_sum
  intro i _
  have hi := moment_update (finish x w) j a i
  rw [hf, hs, moment_comp] at hi
  rw [← word_lift x w hw, show moment (finish x w) i - moment x i =
      ((b i).val : ℤ) - (a i).val by omega, Nat.dist_comm]
  exact circle_min_le (b i) (a i) _

end Mott
