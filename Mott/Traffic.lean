module

public import Mott.Chimes
public import Mott.Clearance
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Simultaneous speed control for all choices of swaps and all subintervals -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}


/-- Number of meetings along one route, including meetings without a displacement. -/
inductive Travels : List (Chime L) → Site L → Site L → ℕ → Prop
  | nil (x : Site L) : Travels [] x x 0
  | step {c : Chime L} {w : List (Chime L)} {x z : Site L} {i : ℕ} (b : Bool)
      (h : Travels w (act c b x) z i) : Travels (c::w) x z (toll c x + i)

theorem Travels.join (h : Travels u x y i) (g : Travels v y z j) :
    Travels (u++v) x z (i+j) := by
  induction h with
  | nil => simpa using g
  | step b _ ih => rw [List.cons_append,Nat.add_assoc]; exact .step b (ih g)

theorem Travels.reverse (h : Travels u x y i) : Travels u.reverse y x i := by
  induction h with
  | nil => exact .nil _
  | @step c w x z i b _ ih =>
    have h₀ : Travels [c] (act c b x) x (toll c (act c b x) + 0) :=
      .step b (by rw [act_self]; exact .nil _)
    have he := ih.join h₀
    simpa [toll_same,Nat.add_comm] using he

theorem Travels.distance (h : Travels u x y i) : separation x y ≤ i := by
  induction h with
  | nil => simp
  | step b _ ih => exact (sep_triangle _ _ _).trans (Nat.add_le_add (moved _ b _) ih)

theorem idle_route (w : List (Chime L)) (x : Site L) : ∃ j, Travels w x x j := by
  induction w with
  | nil => exact ⟨_,.nil _⟩
  | cons c w ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨_,.step false hj⟩

def Slow (w : List (Chime L)) (k : ℕ) : Prop := ∀ x y j, Travels w x y j → j ≤ k

theorem Slow.reverse (h : Slow w k) : Slow w.reverse k :=
  fun x y j hj => h y x j (by simpa using hj.reverse)

theorem Slow.part (h : Slow (u++v++w) k) : Slow v k := by
  intro x y j hj
  obtain ⟨i,hi⟩ := idle_route u x
  obtain ⟨l,hl⟩ := idle_route w y
  have hh := h x y _ ((hi.join hj).join hl)
  omega

theorem Slow.short (h : Slow w k) (hu : u <:+: w) : Slow u k := by
  obtain ⟨v,t,rfl⟩ := hu
  exact h.part

noncomputable def fuel : List (Chime L) → Site L → ℝ
  | [],_ => 1
  | c::w,x =>
    if meets c x then 3 * (fuel w x + fuel w (exchange c x)) else fuel w x

theorem fuel_nonneg (w : List (Chime L)) (x : Site L) : 0 ≤ fuel w x := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons c w ih =>
    rw [fuel]; split
    · exact mul_nonneg (by norm_num) (add_nonneg (ih _) (ih _))
    exact ih _

theorem Travels.paid (h : Travels w x y i) : Real.exp i ≤ fuel w x := by
  induction h with
  | nil => simp [fuel]
  | @step c w x z i b _ ih =>
    rw [Nat.cast_add,Real.exp_add,fuel]
    by_cases hx : meets c x
    · rw [ite_eq_left hx,toll,ite_eq_left hx,Nat.cast_one]
      refine mul_le_mul Real.exp_one_lt_three.le ?_ (Real.exp_pos _).le (by norm_num)
      refine ih.trans ?_
      cases b
      · exact le_add_of_nonneg_right (fuel_nonneg _ _)
      exact le_add_of_nonneg_left (fuel_nonneg _ _)
    rw [ite_eq_right hx,toll,ite_eq_right hx,Nat.cast_zero,Real.exp_zero,one_mul]
    rwa [stay hx] at ih

theorem expected_fuel (hρ : 0 ≤ ρ) (hp : EdgeBound P ρ) (n : ℕ) (x : Site L) :
    (P.words n).eval (fun w => fuel w x) ≤ Real.exp (n*(60*ρ)) := by
  induction n generalizing x with
  | zero => simp [fuel]
  | succ n ih =>
    let M := Real.exp (n*(60*ρ))
    have hM : 0 < M := Real.exp_pos _
    rw [PM.words_cons]
    calc
      _ ≤ P.law.eval (fun c => M + (5*M) * flag (meets c x)) := by
        refine P.law.eval_mono fun c _ => ?_
        by_cases he : meets c x
        · simp only [fuel,ite_eq_left he,Weighted.eval_mul,Weighted.eval_add,flag_one he]
          unfold M
          linarith [ih x,ih (exchange c x)]
        simp only [fuel,ite_eq_right he,flag_zero he,mul_zero,add_zero]
        exact ih x
      _ ≤ M + 5*M*(12*ρ) := by
        rw [Weighted.eval_add,Weighted.const_eval _ P.total,Weighted.eval_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (incidence hρ hp x) (by positivity)) _
      _ = M * (60*ρ+1) := by ring
      _ ≤ M * Real.exp (60*ρ) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hM.le
      _ = _ := by unfold M; rw [← Real.exp_add,Nat.cast_succ,add_mul,one_mul]

theorem speed (hρ : 0 ≤ ρ) (hp : EdgeBound P ρ) (n k : ℕ) :
    (P.words n).event (fun w => ¬Slow w k) ≤
      ((L^3:ℕ):ℝ) * Real.exp (n*(60*ρ)-k) := by
  have ht := (P.words n).markov (A := fun w => ¬Slow w k)
    (f := fun w => ∑ x, fuel w x) (a := Real.exp k)
    (fun w _ => sum_nonneg fun _ _ => fuel_nonneg _ _) (by
      intro w _ hw
      unfold Slow at hw; push Not at hw
      obtain ⟨x,y,j,hj,he⟩ := hw
      exact ((Real.exp_le_exp.mpr (Nat.cast_le.mpr he.le)).trans hj.paid).trans
        (single_le_sum (f := fuel w) (fun x _ => fuel_nonneg _ _) (mem_univ x)))
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),mul_comm _ (Real.exp _)]
  rw [Weighted.eval_sum _ _ (fun x w => fuel w x)] at ht
  refine ht.trans ((sum_le_sum fun x _ => expected_fuel hρ hp n x).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,site_card]

end Chime
end Mott
