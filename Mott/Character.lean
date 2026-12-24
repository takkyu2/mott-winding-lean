module

public import Mott.Twist

/-! # Twisted Gibbs trace is the characteristic function of the same histories -/

@[expose] public section
noncomputable section
open Classical Matrix NormedSpace Finset

namespace Mott

variable {L n : ℕ} {r β : ℝ}

theorem twistGen_eq (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) :
    twistGen L r β i φ =
      diagonal (fun x => (stay β x : ℂ)) +
      (↑(β * r) : ℂ) • ∑ e : Edge L, phase (φ / L) (step e i) •
        (move (L ^ 3) (src e) (dst e)).map Complex.ofRealHom := by
  ext x y
  simp only [twistGen, twistedNamed, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Matrix.one_apply,
    diagonal_apply, stay]
  push_cast
  split <;> ring

theorem move_complex (a b : Site L) (x : Named L) (f : Named L → ℂ) :
    ∑ y, (move (L ^ 3) a b x y : ℂ) * f y =
      ∑ j, if x j = a then f (Function.update x j b) else 0 := by
  simp only [move, of_apply, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : x j = a <;> simp [h, apply_ite Complex.ofReal, ite_mul]

theorem twist_action (r β : ℝ) (i : Axis) (φ : ℝ) (x : Named L) (f : Named L → ℂ) :
    ∑ y, twistGen L r β i φ x y * f y =
      ∑ e : Event L, (rate r β x e : ℂ) * phase (φ / L) (increment e i) * f (advance x e) := by
  rw [twistGen_eq]
  simp only [Matrix.add_apply, diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, add_mul, sum_add_distrib, mul_assoc, sum_mul, ← mul_sum,
    ite_mul, zero_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  rw [sum_comm (f := fun y e => phase (φ / L) (step e i) *
    (↑(move (L ^ 3) (src e) (dst e) x y) * f y)), Fintype.sum_option]
  simp_rw [← mul_sum, move_complex]
  simp [rate, advance, increment, mul_sum, mul_add, mul_ite, apply_ite Complex.ofReal, ite_mul, Fintype.sum_prod_type, mul_assoc]

theorem twist_word_action (r β : ℝ) (i : Axis) (φ : ℝ) (x : Named L)
    (f : Named L → ℂ) (n : ℕ) :
    ∑ y, (twistGen L r β i φ ^ n) x y * f y =
      ∑ w : Word L n, (weight r β x w : ℂ) * phase (φ / L) (displacement w i) * f (finish x w) := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply, ite_mul, displacement]
  | succ n ih =>
    rw [pow_succ' (twistGen L r β i φ) n, sum_words]
    simp only [Matrix.mul_apply, sum_mul, mul_assoc, finish_cons, weight_cons,
      displacement_cons, phase_add, Complex.ofReal_mul]
    rw [sum_comm]
    simp_rw [← mul_sum, ih]
    rw [twist_action]
    simp only [mul_sum]
    refine sum_congr rfl fun e _ => sum_congr rfl fun w _ => ?_
    ring

theorem twist_entry (r β : ℝ) (i : Axis) (φ : ℝ) (x y : Named L) (n : ℕ) :
    (twistGen L r β i φ ^ n) x y =
      ∑ w : Word L n, if finish x w = y then
        (weight r β x w : ℂ) * phase (φ / L) (displacement w i) else 0 := by
  simpa [mul_ite] using (twist_word_action r β i φ x (fun z => if z = y then 1 else 0) n)

theorem raw_character (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) :
    HasSum (fun n => ∑ h : History L n, (raw r β h : ℂ) * phase (φ / L) (displacement h.2.2 i))
      ((Real.exp (offset L β) : ℂ) * ((L ^ 3).factorial : ℂ) * twistedZ L r β i φ) := by
  have hn : ((L ^ 3).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← twisted_named_trace, mul_assoc, mul_div_cancel₀ _ hn]
  simp only [History, Fintype.sum_prod_type, mul_sum]
  apply hasSum_sum
  intro σ _
  apply hasSum_sum
  intro x _
  have h := matrix_series_entry (twistGen L r β i φ) x (x ∘ σ)
  have he : exp (twistGen L r β i φ) = Real.exp (offset L β) •
      exp (-β • twistedNamed L r i φ) := exp_shift _ _
  simp only [he, Matrix.smul_apply, Complex.real_smul, twist_entry, mul_sum, mul_ite, mul_zero] at h
  simpa only [raw, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero, ite_mul,
    zero_mul, mul_assoc] using h

theorem phase_winding (hL : 0 < L) (h : History L n) (hh : mass r β h ≠ 0)
    (i : Axis) (φ : ℝ) :
    phase (φ / L) (displacement h.2.2 i) = phase φ (winding h.2.2 i) := by
  rw [winding_eq h hh, phase, phase]
  push_cast
  have : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  congr 1
  field_simp

theorem characteristic (hL : 0 < L) (r β : ℝ) (i : Axis) (φ : ℝ) :
    HasSum (fun n => ∑ h : History L n, (mass r β h : ℂ) * phase φ (winding h.2.2 i))
      (twistedZ L r β i φ / (Z L r β : ℂ)) := by
  have hn : ((L ^ 3).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have s := ((raw_character L r β i φ).mul_left (↑(Real.exp (-(offset L β))) : ℂ)).div_const
    (((L ^ 3).factorial : ℂ) * Z L r β)
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul, mul_div_mul_left _ _ hn] at s
  refine s.congr_fun ?_
  intro n
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun h _ => ?_
  have hc : (mass r β h : ℂ) * phase φ (winding h.2.2 i) =
      (mass r β h : ℂ) * phase (φ / L) (displacement h.2.2 i) := by
    by_cases hh : mass r β h = 0
    · simp [hh]
    · rw [phase_winding hL h hh]
  rw [hc]
  simp only [mass, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

theorem cos_characteristic (hL : 0 < L) (r β : ℝ) (i : Axis) (φ : ℝ) :
    HasSum (fun n => ∑ h : History L n, mass r β h * Real.cos (φ * winding h.2.2 i))
      ((twistedZ L r β i φ).re / Z L r β) := by
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, phase_re, Complex.div_ofReal_re]
    using Complex.hasSum_re (characteristic hL r β i φ)

end Mott
