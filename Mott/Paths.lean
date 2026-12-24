module

public import Mott.Canonical
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Fin

/-! # Positive expansion as finite ordered words of actual labelled hops
A diagonal event does nothing. Every non-diagonal event specifies one directed
bond and one label, with rate zero when that label is elsewhere. -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace

namespace Mott

abbrev Event (L : ℕ) := Option (Edge L × Fin (L ^ 3))
abbrev Word (L n : ℕ) := Fin n → Event L
abbrev History (L n : ℕ) := Wiring (L ^ 3) × Named L × Word L n

variable {L n : ℕ} {r β : ℝ}

def advance (x : Named L) (e : Event L) : Named L :=
  e.elim x fun p => Function.update x p.2 (dst p.1)

def rate (r β : ℝ) (x : Named L) (e : Event L) : ℝ :=
  e.elim (stay β x) fun p => if x p.2 = src p.1 then β * r else 0

def finish (x : Named L) (w : Word L n) : Named L := (List.ofFn w).foldl advance x

def weight (r β : ℝ) (x : Named L) (w : Word L n) : ℝ :=
  (List.ofFn w).foldr
    (fun e f y => rate r β y e * f (advance y e)) (fun _ => (1 : ℝ)) x

/-- Positive weights before normalization. The factor 1/n! integrates the ordered times. -/
def raw (r β : ℝ) (h : History L n) : ℝ :=
  if finish h.2.1 h.2.2 = h.2.1 ∘ h.1 then
    (n.factorial : ℝ)⁻¹ * weight r β h.2.1 h.2.2 else 0

/-- Joint mass of the permutation, initial configuration and entire finite word. -/
def mass (r β : ℝ) (h : History L n) : ℝ :=
  Real.exp (-(offset L β)) * raw r β h / (Nat.factorial (L ^ 3) * Z L r β)

theorem sum_words {A : Type} [AddCommMonoid A] (f : Word L (n+1) → A) :
    ∑ w, f w = ∑ e : Event L, ∑ w : Word L n, f (Fin.cons e w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

@[simp] theorem finish_cons (x : Named L) (e : Event L) (w : Word L n) :
    finish x (Fin.cons e w) = finish (advance x e) w := by
  simp only [finish, List.ofFn_cons, List.foldl_cons]

@[simp] theorem weight_cons (r β : ℝ) (x : Named L) (e : Event L) (w : Word L n) :
    weight r β x (Fin.cons e w) = rate r β x e * weight r β (advance x e) w := by
  simp only [weight, List.ofFn_cons, List.foldr_cons]

@[simp] theorem finish_nil (x : Named L) (w : Word L 0) : finish x w = x := by simp [finish]

@[simp] theorem weight_nil (r β : ℝ) (x : Named L) (w : Word L 0) : weight r β x w = 1 :=
  by simp [weight]

theorem rate_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (x : Named L) (e : Event L) :
    0 ≤ rate r β x e := by
  cases e with
  | none => exact stay_nonneg hb _
  | some p =>
    simp only [rate, Option.elim_some]
    split
    · exact mul_nonneg hb hr
    · exact le_rfl

theorem weight_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (x : Named L) (w : Word L n) :
    0 ≤ weight r β x w := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨e, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).surjective w
    rw [Fin.consEquiv_apply, weight_cons]
    exact mul_nonneg (rate_nonneg hr hb _ _) (ih _ _)

theorem raw_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (h : History L n) : 0 ≤ raw r β h := by
  unfold raw
  split
  · exact mul_nonneg (by positivity) (weight_nonneg hr hb _ _)
  · exact le_rfl

theorem mass_nonneg (hr : 0 ≤ r) (hb : 0 ≤ β) (h : History L n) : 0 ≤ mass r β h :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (raw_nonneg hr hb _))
    (mul_nonneg (Nat.cast_nonneg _) (Z_pos L hr hb).le)

theorem generator_action (r β : ℝ) (x : Named L) (f : Named L → ℝ) :
    ∑ y, generator L r β x y * f y =
      ∑ e : Event L, rate r β x e * f (advance x e) := by
  simp only [generator, Matrix.add_apply, diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, add_mul, sum_add_distrib, mul_assoc, sum_mul, ← mul_sum, ite_mul, zero_mul]
  rw [sum_comm (f := fun y e => move (L ^ 3) (src e) (dst e) x y * f y),
    Fintype.sum_option]
  simp [rate, advance, move_apply_sum, mul_sum, mul_add, mul_ite, ite_mul, Fintype.sum_prod_type, mul_assoc]

theorem word_action (r β : ℝ) (x : Named L) (f : Named L → ℝ) (n : ℕ) :
    ∑ y, (generator L r β ^ n) x y * f y =
      ∑ w : Word L n, weight r β x w * f (finish x w) := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply, ite_mul]
  | succ n ih =>
    rw [pow_succ' (generator L r β) n, sum_words]
    simp only [Matrix.mul_apply, sum_mul, mul_assoc, finish_cons, weight_cons]
    rw [sum_comm]
    simp_rw [← mul_sum, ih]
    exact generator_action r β x (fun y => ∑ w : Word L n, weight r β y w * f (finish y w))

theorem word_entry (r β : ℝ) (x y : Named L) (n : ℕ) :
    (generator L r β ^ n) x y =
      ∑ w : Word L n, if finish x w = y then weight r β x w else 0 := by
  simpa [mul_ite] using (word_action r β x (fun z => if z = y then 1 else 0) n)

theorem raw_marginal (L : ℕ) (r β : ℝ) (σ : Wiring (L ^ 3)) :
    HasSum (fun n => ∑ x : Named L, ∑ w : Word L n, raw r β (σ, x, w))
      (Real.exp (offset L β) * insertedTrace (labelledThermal L r β) σ) := by
  unfold insertedTrace
  rw [mul_sum]
  apply hasSum_sum
  intro x _
  have h := matrix_series_entry (generator L r β) x (x ∘ σ)
  simp only [smul_eq_mul, word_entry, exp_generator, Matrix.smul_apply, mul_sum, mul_ite, mul_zero] at h
  exact h

theorem mass_marginal (L : ℕ) (r β : ℝ) (σ : Wiring (L ^ 3)) :
    HasSum (fun n => ∑ x : Named L, ∑ w : Word L n, mass r β (σ, x, w)) (prob L r β σ) := by
  have h := ((raw_marginal L r β σ).mul_left (Real.exp (-(offset L β)))).div_const
    (Nat.factorial (L ^ 3) * Z L r β)
  rw [← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  simpa only [mass, prob, ← sum_div, ← mul_sum] using h

theorem mass_total (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    HasSum (fun n => ∑ h : History L n, mass r β h) 1 := by
  simp only [History, Fintype.sum_prod_type]
  rw [← prob_total L hr hb]
  exact hasSum_sum fun σ _ => mass_marginal L r β σ

end Mott
