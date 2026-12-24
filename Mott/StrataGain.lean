module

public import Mott.Strata

/-! # Reservoir comparison for a fixed history, averaging the actual random wiring -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S U V ι α : Type} [Fintype S] [Fintype U] [Fintype V] [Fintype ι]
  {p : ℕ} [NeZero p] {n : Occ S p} {q : Tip S p} {ok : S → Prop}
  {e : Fin p ↪ α} {f : Perm α} {g : U → S} {T : Finset α}
variable {A : ι → Weighted S} {x : ι × V → U → S} {c d : ℝ}
variable {Ω : Type} {δ : ℝ}

namespace Strata
open Samplers
variable [Finite α] [DecidableEq α] [Nonempty ι] [Nonempty V] [Nonempty U]

omit [Nonempty U] in
theorem reservoir (h : Strata A x) (ho : ∀ z, ok z → number q.1 z = 1)
    (hs : SectionOf f q.2 e) (hc : 0 ≤ c)
    (hp : (p:ℝ) ≤ c*Fintype.card U*Fintype.card (ι × V))
    (hT : (T.card:ℝ) ≤ d * Fintype.card U) (k : ℕ) :
    (Fintype.card U : ℝ)^2 * meetings A k q ≤
      Fintype.card U * (unif (ι × V)).eval (fun w =>
        (returns f (draw q.1 ok e (x w) ∪ T) (draw q.1 ok e (x w)) : ℝ)) +
        (c*d*(Fintype.card U:ℝ)^2) * largest q.2 +
        2 * (Fintype.card U:ℝ)^2 * discarded A ok := by
  refine (h.lower ho hs k).trans (add_le_add_left ?_ _)
  refine (unif (ι × V)).reservoir (draw := fun w => draw q.1 ok e (x w))
    hs (NeZero.pos _) hc (Nat.cast_nonneg _) (fun w _ => draw_section _ _ _ _)
    (fun i => h.marginal ho e i hp) ?_ hT
  exact fun w _ => Nat.cast_le.mpr (draw_size _ _ _ _)

theorem conditional (h : Strata A x) (ho : ∀ z, ok z → number n z = 1)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*Fintype.card U*Fintype.card (ι × V))
    (hT : (T.card:ℝ) ≤ d * Fintype.card U)
    (P : Weighted Ω) (hP : P.total = 1) (σ : Ω → Wiring p) (run : Ω → Perm α)
    (hs : ∀ w, SectionOf (run w) (σ w) e)
    (hr : ∀ w, P.eval (fun b =>
      (returns (run b) (draw n ok e (x w) ∪ T) (draw n ok e (x w)) : ℝ)) ≤
      Fintype.card U * δ) (k : ℕ) :
    P.eval (fun b => meetings A k (n,σ b)) ≤
      δ + c*d*P.eval (fun b => largest (σ b)) + 2*discarded A ok := by
  have hmain := P.eval_mono fun w _ => h.reservoir (q := (n,σ w)) ho (hs w) hc hp hT k
  simp only [P.eval_mul,P.eval_add,P.const_eval hP] at hmain
  have hl := (unif (ι × V)).eval_upper (unif_total _) fun w _ => hr w
  rw [Weighted.eval_swap] at hl
  have hu : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ (pow_pos hu 2)
  linarith only [hmain,mul_le_mul_of_nonneg_left hl hu.le]

end Strata

theorem pair_from_meetings (Q : Weighted (Tip S p)) (hQ : Q.total = 1)
    (hn : 2 ≤ p) (hc : 0 < c) (hd : 0 < d) (k : ℕ) (A : ι → Weighted S)
    (hl : 1/3 ≤ (Q.paired (unif ι)).eval (fun z => z.1.cross k (A z.2) (A z.2)))
    (hu : Q.eval (meetings A k) ≤ 1/8 + c*d*Q.eval (fun z => largest z.2)) :
    (1/(8*c*d))^2 ≤ Q.eval (fun z => pair z.2) + 1 / (p:ℝ) := by
  rw [Weighted.paired_eval] at hl
  change 1/3 ≤ Q.eval (meetings A k) at hl
  have h : 1/(8*c*d) ≤ Q.eval (fun z => largest z.2) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl,hu]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans
    ((Q.square_mean hQ _).trans ((Q.eval_mono fun z _ => largest_bound hn z.2).trans_eq ?_))
  rw [Q.eval_add,Q.const_eval hQ]

end Mott
