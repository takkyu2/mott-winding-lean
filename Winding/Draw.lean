module

public import Winding.Center

/-! # Conditional probability of an almost full sample -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

variable {Ω : Type} {A : Point → Prop} {P : Weighted Ω} {test : Ω → Point → Prop}
  {V U : Finset Point} {k l j n : ℕ} {θ : ℝ}

variable {p B t : ℕ} [NeZero p] [NeZero L] {a : Fin p} {q : Tip (Site L) p}


variable {η : ℝ}

def missed (L : ℕ) [NeZero L] (ℓ : Layout H) (a : Fin p) (q : Tip (Site L) p)
    (v : Site t) (X : Point) :=
  flag (¬whole L ℓ.B a q (center H ℓ.B v X))

def sampled (ℓ : Layout H) (l j : ℕ) (η : ℝ) (a : Fin p) (q : Tip (Site L) p)
    (w : BoxDraw ℓ l j) (v : Site t) :=
  gridAvg ℓ l j w (missed L ℓ a q v) ≤ 2*η

theorem missing_mean [NeZero t] (h : 72*ℓ.B+t ≤ H) (h' : H ≤ 8*t)
    (hj : j ≤ l) (i : ℓ.Index l)
    (hi : 1-ζ ≤ (ℓ.area L l i).eval (touched {a} q)) (hη : (ℓ.B+1:ℝ)*(512*ζ) ≤ η) :
    (unif (Site (ℓ.b^j))).eval (fun u => (unif (Site t)).eval fun v =>
      gridAvg ℓ l j (i,u) (missed L ℓ a q v)) ≤ η := by
  let f (x : Site L) := flag (¬ claimed a q x)
  have he : (ℓ.area L l i).eval f ≤ ζ := by
    have hh : f = fun x => 1-touched {a} q x := by
      funext x
      change flag (¬claimed a q x) = 1-flag (claimed a q x)
      by_cases hx : claimed a q x
      · rw [flag_zero (not_not.mpr hx),flag_one hx,sub_self]
      rw [flag_one hx,flag_zero hx,sub_zero]
    have : NeZero (ℓ.sideAt l) := ⟨(ℓ.side_pos l).ne'⟩
    rw [hh,Weighted.eval_sub,Weighted.const_eval _ (show (ℓ.area L l i).total = 1 from
      boxLaw_total _ _ _)]
    linarith
  refine le_trans (b := (unif (Site (ℓ.b^j))).eval (fun u => gridAvg ℓ l j (i,u)
    (fun X => ((ℓ.B:ℝ)+1) * (512 * (boxLaw L H X).eval f)))) ?_ ?_
  · apply Weighted.eval_mono
    intro u _
    unfold gridAvg
    rw [Weighted.eval_swap]
    exact Weighted.eval_mono _ fun v _ => diag_failure h h' (pickBox ℓ l j (i,u) v)
  · rw [grid_cover hj]
    simp only [Weighted.eval_mul,← boxLaw_mul L ℓ.width (pow_pos ℓ.base_pos l)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 512)) (by positivity)).trans hη

theorem half_mean (Q : Weighted Ω) (hq : Q.total = 1)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (hη : 0 < η) (h : Q.eval f ≤ η) :
    1 ≤ 2*Q.event (fun ω => f ω ≤ 2*η) := by
  have he := Q.eval_mono (f := fun _ => 2*η)
    (g := fun ω => (2*η)*flag (f ω ≤ 2*η) + f ω) (fun ω _ => by
      by_cases hw : f ω ≤ 2*η
      · rw [flag_one hw,mul_one]
        exact le_add_of_nonneg_right (hf ω)
      rw [flag_zero hw,mul_zero,zero_add]
      exact (not_le.mp hw).le)
  rw [Weighted.const_eval _ hq,Weighted.eval_add,Weighted.eval_mul] at he
  rw [Weighted.event_flag]
  apply le_of_mul_le_mul_left _ hη
  linarith only [he,h]

theorem reselect [NeZero t] (h : 72*ℓ.B+t ≤ H) (h' : H ≤ 8*t)
    (hj : j ≤ l) (hη : (ℓ.B+1:ℝ)*(512*ζ) ≤ η) (hη' : 0 < η)
    (a : Fin p) (q : Tip (Site L) p) :
    oneBox ζ (ℓ.area L l) a q ≤ 2*(unif (BoxDraw ℓ l j)).eval (fun w =>
      (unif (Site t)).event (sampled ℓ l j η a q w)) := by
  rw [oneBox,Weighted.event_flag,unif_prod,← Weighted.eval_mul]
  apply Weighted.eval_mono
  intro i _
  by_cases hi : 1-ζ ≤ (ℓ.area L l i).eval (touched {a} q)
  · rw [flag_one hi]
    let Q := unif (Site (ℓ.b^j) × Site t)
    have hm : Q.eval (fun s => gridAvg ℓ l j (i,s.1) (missed L ℓ a q s.2)) ≤ η := by
      rw [unif_prod]
      exact missing_mean h h' hj i hi hη
    have hh := half_mean Q (unif_total _) _ (fun s => Weighted.eval_nonneg _
      (fun _ _ => flag_nonneg _)) hη' hm
    rw [Weighted.event_flag,unif_prod] at hh
    exact hh
  rw [flag_zero hi]
  exact mul_nonneg zero_le_two (Weighted.eval_nonneg _ fun _ _ => Weighted.event_nonneg _ _)

end Mott.Wind
