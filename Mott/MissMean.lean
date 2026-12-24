module

public import Mott.Canopy
public import Mott.Tally

/-! # Converting joint failure bounds with a canonical prefactor into a density estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {r j' t : ℕ} {X Y : Point} {V U W : Finset Point}

variable {A A' : Point → Prop} {G G' : ℕ → Point → Prop} {o : Point}
variable {P : Weighted Ω} {D θ : ℝ} {test : Ω → Point → Prop}

theorem misses_product (test : Ω → Point → Prop) (V : Finset Point) (ω : Ω) :
    (∏ X ∈ V, flag (¬test ω X)) = flag (misses test V ω) := by
  by_cases h : misses test V ω
  · rw [flag_one h]
    exact prod_eq_one fun X hx => flag_one (h X hx)
  rw [flag_zero h]
  unfold misses at h; push Not at h
  obtain ⟨X,hx,he⟩ := h
  exact prod_eq_zero hx (flag_zero (not_not.mpr he))

theorem misses_exp (test : Ω → Point → Prop) (V : Finset Point) (ω : Ω) :
    Real.exp ((1/2) * ∑ X ∈ V, flag (¬test ω X)) ≤
      ∑ W ∈ V.powerset, flag (misses test W ω) := by
  have hs : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  rw [mul_sum,Real.exp_sum]
  simp_rw [← misses_product]
  rw [← prod_add_one]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun X _ => ?_
  by_cases he : test ω X
  · rw [flag_zero (not_not.mpr he),mul_zero,Real.exp_zero,zero_add]
  rw [flag_one he,mul_one,one_add_one_eq_two]
  exact hs

theorem misses_average (hp : P.total = 1) (ht : 0 ≤ θ)
    (hh : ∀ W ⊆ V, P.event (misses test W) ≤ D*θ^W.card) :
    P.eval (fun ω => ∑ X ∈ V, flag (¬test ω X)) ≤
      2*D + 2*V.card*θ := by
  have h : P.eval (fun ω => Real.exp ((1/2) * ∑ X ∈ V, flag (¬test ω X))) ≤
      Real.exp (D+V.card*θ) * P.total := by
    rw [hp,mul_one,Real.exp_add,Real.exp_nat_mul]
    refine (P.eval_mono (fun ω _ => misses_exp test V ω)).trans ?_
    rw [P.eval_sum]
    refine (sum_le_sum fun W hw => hh W (mem_powerset.mp hw)).trans ?_
    rw [← mul_sum,show (∑ W ∈ V.powerset, θ^W.card) = (θ+1)^V.card by
      simpa only [prod_const] using (prod_add_one (f := fun _ => θ) V).symm]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D))
      (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp θ) _) (by positivity)
      (Real.exp_pos _).le
  have he := P.eval_le_of_exp h
  rw [P.eval_mul,hp,mul_one] at he
  linarith only [he]

theorem unrestricted (b n : ℕ) (V : Finset Point) : Spread b n V.card V :=
  ⟨Nat.le_mul_of_pos_right _ (by positivity),fun _ _ =>
    (card_filter_le _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))⟩

theorem raised_average (hp : P.total = 1)
    (h : ∀ r, Rare b n r P test D θ) (hk : k ≤ n) (V : Finset Point) :
    P.eval (fun ω => ∑ X ∈ V, flag (¬ready b (test ω) k X)) ≤
      2*D + 2*V.card*θ^(2^k) := by
  refine misses_average (test := raised b k test) hp (pow_nonneg (h 1).rate _) ?_
  intro W _
  rw [← pow_mul]
  exact (h W.card).bound hk (unrestricted _ _ _)

end BoxGrid
end Mott
