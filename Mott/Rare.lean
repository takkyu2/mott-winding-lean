module

public import Mott.Spine

/-! # Joint failure bounds for a hierarchy with one missing child -/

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


def misses (test : Ω → Point → Prop) (U : Finset Point) (ω : Ω) := ∀ X ∈ U, ¬test ω X

def raised (b k : ℕ) (test : Ω → Point → Prop) := fun ω => ready b (test ω) k

structure Rare (b n r : ℕ) (P : Weighted Ω) (test : Ω → Point → Prop) (D θ : ℝ) : Prop where
  positive : 0 < b
  scale : 0 ≤ D
  rate : 0 ≤ θ
  base : ∀ V, Spread b n r V →
    (b^6:ℝ)^V.card * P.event (misses test V) ≤ D * θ^V.card

theorem Rare.step (h : Rare b n r P test D θ) (hk : k ≤ n)
    (hu : Spread b (n-k) r U) :
    (b^6:ℝ)^U.card * P.event (misses (raised b k test) U) ≤ D * θ^(2^k*U.card) := by
  induction k generalizing U with
  | zero =>
    have he : raised b 0 test = test := by funext ω X; exact propext ready_zero
    rw [he,pow_zero,one_mul]
    exact h.base _ (by simpa using hu)
  | succ k ih =>
    let e := fun (g : Fork b U) ω => proper g ∧ misses (raised b k test) (branch g) ω
    have he : P.event (misses (raised b (k+1) test) U) ≤ ∑ g, P.event (e g) := by
      refine P.event_union univ e ?_
      intro ω _ hh
      obtain ⟨g,hg,hg'⟩ := all_double (U := U) fun X hX => unready.mp (hh X hX)
      exact ⟨g,mem_univ _,hg,hg'⟩
    let c : ℝ := (b^6:ℝ)^U.card
    let u := D * θ^(2^(k+1)*U.card)
    have hp := h.positive
    have hc : 0 < c := by unfold c; positivity
    have h' (g : Fork b U) : c^2 * P.event (e g) ≤ u := by
      by_cases hg : proper g
      · have hi := ih (U := branch g) (by omega)
          (by rw [show n-k = n-(k+1)+1 by omega]; exact hu.branch g)
        rw [branch_card hg,pow_mul,show 2^k * (U.card*2) = 2^(k+1)*U.card by ring] at hi
        exact le_trans (mul_le_mul_of_nonneg_left
          (P.event_mono (fun _ _ h' => h'.2)) (sq_nonneg _)) hi
      have hz : P.event (e g) = 0 := by
        simp only [e,hg,false_and,Weighted.event_flag,flag_zero (not_false),
          Weighted.eval_const,zero_mul]
      rw [hz,mul_zero]
      exact mul_nonneg h.scale (pow_nonneg h.rate _)
    have hl := sum_le_sum (s := univ) fun g _ => h' g
    rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ,fork_count,Nat.cast_pow,Nat.cast_pow] at hl
    apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left he (mul_nonneg hc.le hc.le)) ?_
    rw [sq] at hl
    exact hl

theorem Rare.bound (h : Rare b n r P test D θ) (hk : k ≤ n)
    (hu : Spread b (n-k) r U) :
    P.event (misses (raised b k test) U) ≤ D * θ^(2^k*U.card) := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast h.positive
  exact le_trans (le_mul_of_one_le_left (P.event_nonneg _)
    (one_le_pow₀ (one_le_pow₀ hb))) (h.step hk hu)

theorem Rare.one (h : Rare b n 1 P test D θ) (hk : k ≤ n) (X : Point) :
    P.event (fun ω => ¬ready b (test ω) k X) ≤ D * θ^(2^k) := by
  have he := h.bound hk (spread_one _ _ X)
  unfold misses raised at he
  simpa using he

end BoxGrid
end Mott
