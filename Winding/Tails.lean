module

public import Winding.Subgrid

/-! # Exponential bound on the lower layers, before removing the projection factor -/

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

def toleranceAt (k : ℕ) : ℝ := 1/(32*2^k)

theorem tail_small (h : 0 ≤ θ) (ht : θ ≤ 1/128) (k : ℕ) :
    θ^(2^k) ≤ toleranceAt k / 4 := by
  induction k with
  | zero => norm_num [toleranceAt]; linarith
  | succ k ih =>
    have he : 2*toleranceAt (k+1) = toleranceAt k := by
      unfold toleranceAt; rw [pow_succ]; field_simp
    linarith only [he,spike h (ht.trans (by norm_num)) k,ih]

theorem tolerances (n : ℕ) : ∑ k ∈ range n, toleranceAt k ≤ 1/16 := by
  suffices hh : ∑ k ∈ range n, toleranceAt k + 2*toleranceAt n = 1/16 by
    have hn : 0 < toleranceAt n := by unfold toleranceAt; positivity
    linarith
  induction n with
  | zero => norm_num [toleranceAt]
  | succ n ih =>
    rw [sum_range_succ]
    have he : 2*toleranceAt (n+1) = toleranceAt n := by
      unfold toleranceAt; rw [pow_succ]; field_simp
    linarith only [he,ih]

theorem powerset_all (x : ℝ) (U : Finset Point) :
    (∑ W ∈ U.powerset, x^W.card) = (x+1)^U.card := by
  simpa only [Finset.prod_const] using (prod_add_one (f := fun _ => x) U).symm

theorem exp_misses (h : ∀ r, Rare ℓ.b ℓ.n r P test D θ) (hk : k ≤ ℓ.n) (U : Finset Point) :
    P.eval (fun ω => Real.exp ((1/2)*∑ X ∈ U, flag (¬ready ℓ.b (test ω) k X))) ≤
      D * Real.exp (U.card * θ^(2^k)) := by
  refine le_trans (P.eval_mono fun ω _ => misses_exp (raised ℓ.b k test) U ω) ?_
  rw [P.eval_sum,Real.exp_nat_mul]
  have hh (W) (_ : W ∈ U.powerset) :
      P.eval (fun ω => flag (misses (raised ℓ.b k test) W ω)) ≤ D*(θ^(2^k))^W.card := by
    rw [← pow_mul]
    exact (h W.card).bound hk (unrestricted _ _ _)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,powerset_all]
  have hn := (h 1).rate
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
    (h 1).scale

def surplus (ℓ : Layout H) (U : Finset Point) (k : ℕ) (A : Point → Prop) :=
  U.card * toleranceAt k < ∑ X ∈ U, flag (¬ready ℓ.b A k X)

theorem surplus_bound (h : ∀ r, Rare ℓ.b ℓ.n r P test D θ)
    (hk : k ≤ ℓ.n) (ht : θ ≤ 1/128) (hd : D ≤ Real.exp ℓ.capacity)
    (hu : 256*(2:ℝ)^k * ℓ.capacity ≤ U.card) :
    P.event (fun ω => surplus ℓ U k (test ω)) ≤ 1/(ℓ.capacity:ℝ) := by
  let d := (U.card:ℝ)*toleranceAt k
  have hb (ω) (_ : ω ∈ P.dom) (hw : surplus ℓ U k (test ω)) :
      Real.exp (1/2*d) ≤ Real.exp ((1/2)*∑ X ∈ U, flag (¬ready ℓ.b (test ω) k X)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw.le (by norm_num))
  have hm := (P.markov (fun _ _ => (Real.exp_pos _).le) hb).trans
    ((exp_misses h hk U).trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le))
  have hj : 8*ℓ.capacity ≤ d := by
    unfold d toleranceAt
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [hu]
  have hi := mul_le_mul_of_nonneg_left (tail_small (h 1).rate ht k) (Nat.cast_nonneg (α := ℝ) U.card)
  have he : ℓ.capacity + U.card * θ^(2^k) ≤ 1/2*d + -(ℓ.capacity:ℝ) := by
    unfold d at *
    linarith only [hi,hj]
  have hv : Real.exp (-(ℓ.capacity:ℝ)) ≤ 1/(ℓ.capacity:ℝ) := by
    rw [Real.exp_neg,← one_div]
    have he' : (ℓ.capacity:ℝ) ≤ Real.exp ℓ.capacity :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr ℓ.cap) he'
  refine le_trans ?_ hv
  apply le_of_mul_le_mul_left _ (Real.exp_pos (1/2*d))
  rw [← Real.exp_add]
  exact hm.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr he)

end Mott.Wind
