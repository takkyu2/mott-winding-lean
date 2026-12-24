module

public import Winding.RecordProduct

/-! # The exponential series uses exactly the original labelled words -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator
namespace Mott.Wind.Recorder
variable (P : Recorder)
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} {r B t : ℝ}

theorem jet_action (hL : 3 ≤ L) (r B : ℝ) (x : Named L) (i : Axis)
    (C : Finset (Particle L)) (a : Three) (g : Store (Site L) (L^3) → ℝ) :
    (∑ z, addJet P (seam i) C (generator L r B) (x,a) z * g z) =
      ∑ e : Event L, rate r B x e *
        ∑ k : Three, P.read (atomD C i e) a k * g (advance x e,k) := by
  rw [Fintype.sum_prod_type]
  simp only [addJet,of_apply,mul_assoc,← mul_sum]
  rw [generator_action r B x (fun y =>
    ∑ k : Three, P.read (raw (L^3) (seam i) C x y) a k * g (y,k))]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : rate r B x e = 0
  · rw [he,zero_mul,zero_mul]
  rw [raw_event hL _ _ _ _ he]

theorem jet_words (hL : 3 ≤ L) (r B : ℝ) (x y : Named L) (i : Axis)
    (C : Finset (Particle L)) (a b : Three) (n : ℕ) :
    (addJet P (seam i) C (generator L r B) ^ n) (x,a) (y,b) =
      ∑ w : Word L n, if finish x w = y then
        weight r B x w * P.read (turn w i C) a b else 0 := by
  induction n generalizing x a with
  | zero =>
    have ht (w : Word L 0) : turn w i C = 0 := by simp [turn,seamHops]
    by_cases h : x = y <;> simp [ht,Matrix.one_apply,h,P.zero]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,jet_action P hL,sum_words]
    refine sum_congr rfl fun e _ => ?_
    simp only [ih,finish_cons,weight_cons,turn_cons,P.add,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases he : finish (advance x e) w = y
    · simp only [he,ite_true,Matrix.mul_apply,mul_sum]
      exact sum_congr rfl fun k _ => by ring
    simp [he]

theorem jet_exponential (L : ℕ) (r B h : ℝ) (i : Axis) (C : Finset (Particle L)) :
    exp (addJet P (seam i) C (generator L r B)) = Real.exp (offset L B) •
      propagated P (seam i) (L^3) h B (cubicRates L r) C := by
  rw [generator_eq, jet_sum, jet_smul, jet_smul, jet_one P (seam_diag i),exp_shift]
  unfold propagated
  rw [drift_cubic,← jet_smul P _ _ (-B),← jet_smul P _ _ B,smul_neg,neg_smul]

theorem jet_raw (hL : 3 ≤ L) (r B h : ℝ) (i : Axis) (C : Finset (Particle L))
    (x y : Named L) :
    HasSum (fun n => ∑ w : Word L n,
      (if finish x w = y then (n.factorial : ℝ)⁻¹ * weight r B x w else 0) *
      P.read (turn w i C) 0 2)
      (Real.exp (offset L B) * propagated P (seam i) (L^3) h B (cubicRates L r) C
        (x,0) (y,2)) := by
  have hs := matrix_series_entry (addJet P (seam i) C (generator L r B)) (x,0) (y,2)
  rw [jet_exponential P L r B h,Matrix.smul_apply,smul_eq_mul] at hs
  simpa only [smul_eq_mul,jet_words P hL,ite_mul,mul_ite,mul_zero,zero_mul,
    mul_sum,mul_assoc] using hs

theorem jet_mass (hL : 3 ≤ L) (r B h : ℝ) (i : Axis) (σ : Wiring (L^3))
    (C : Finset (Particle L)) (x : Named L) :
    HasSum (fun n => ∑ w : Word L n, mass r B (σ,x,w) * P.read (turn w i C) 0 2)
      (propagated P (seam i) (L^3) h B (cubicRates L r) C (x,0) (x ∘ σ,2) /
        (Nat.factorial (L^3) * Z L r B)) := by
  have hs := ((jet_raw P hL r B h i C x (x ∘ σ)).mul_left (Real.exp (-(offset L B)))).div_const
    (Nat.factorial (L^3) * Z L r B)
  rw [← mul_assoc (Real.exp _),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hs
  simpa only [mass,Mott.raw,div_mul_eq_mul_div,mul_assoc,mul_sum,sum_div] using hs

end Mott.Wind.Recorder
