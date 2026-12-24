module

public import Winding.TiltCharge

/-! # Uniform physical-mesh estimates for the small hopping branch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter Matrix
namespace Mott.Wind.Economy
open scoped Topology Matrix.Norms.Operator
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T : ℕ} {q r h t : ℝ}
  {u v : Occ S p} {a b : S}


variable (P : MeshLaw (L^3) J (cubicRates L r) h t)

theorem tally_mean (hr : 0 < r) (hs : Light L r t) (hb : 1 ≤ t*J*r^2) (ht : T ≤ J) :
    (P.strip T).eval (Steps.tally (toll L t)) ≤ 10002*t*T*r^2*((L^3:ℕ):ℝ) := by
  have hj : 0 < J := Nat.pos_of_ne_zero fun he => by have := P.span; norm_num [he] at this
  have hf := slot_floor P.filling P.rate P.positive.le h J
  have hc := tilted_trace P.positive.le hr hs J
  refine (tally_bound (slice_nonneg h P.rate P.positive.le) (slice_anonymous _ _ _ _)
    (slice_anonymous _ _ _ _) (toll_anon _ _) (toll_step P.diag) ht hj
    (zero_lt_one.trans_le hf) (hc.trans (le_mul_of_one_le_right (Real.exp_pos _).le hf))).trans ?_
  rw [div_le_iff₀ (by positivity),driftCap]
  linarith only [mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (T:ℝ)*((L^3:ℕ):ℝ) by positivity)]

theorem moves_mean (hr : 0 < r) (hs : Light L r t) (hb : 1 ≤ t*J*r^2) (ht : T ≤ J) :
    (P.strip T).eval (Steps.tally (displaced (L^3) (Site L))) ≤
      10002*t*T*r^2*((L^3:ℕ):ℝ) := by
  refine le_trans ((P.strip T).eval_mono fun z _ => ?_) (tally_mean P hr hs hb ht)
  exact sum_le_sum fun j _ => le_add_of_nonneg_right
    (mul_nonneg (half_pos P.positive).le (energy_pos _))

theorem energy_mean (hr : 0 < r) (hs : Light L r t) (hb : 1 ≤ t*J*r^2) :
    P.law.eval (fun z => potential z.1) ≤ 20004*r^2*((L^3:ℕ):ℝ) := by
  have hj : 1 ≤ J := Nat.pos_of_ne_zero fun he => by have := P.span; norm_num [he] at this
  apply le_of_mul_le_mul_left _ (half_pos P.positive)
  rw [← P.strip_eval hj,← Weighted.eval_mul]
  refine le_trans ((P.strip 1).eval_mono fun z _ => ?_) ((tally_mean P hr hs hb hj).trans_eq
    (by push_cast; ring))
  rw [Steps.tally,Fintype.sum_unique,show (default:Fin 1) = 0 by rfl,Steps.read,
    Steps.start_zero,toll,of_apply,occupation_place,displaced,of_apply]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => flag_nonneg _)

end Mott.Wind.Economy
