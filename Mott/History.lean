module

public import Mott.Conditional
public import Mott.Charge

/-! # Comparing the actual canonical occupation histories with the gas -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ}

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}

namespace MeshLaw
variable (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))

theorem histories_pos (hp : p ≤ K) :
    0 < (fixedLaw K n m p h P.rate P.positive.le).total := by
  rw [fixed_total hp,mesh,← pow_mul,← tips_total (P.pos _) ((slice_anonymous _ _ _ _).pow _)]
  exact P.mass

theorem histories_total (hp : p ≤ K) : (P.histories K).total = 1 :=
  Weighted.unit_total _ (P.histories_pos hp)

theorem histories_sector (K : ℕ) :
    (fixedLaw K n m p h P.rate P.positive.le).total =
      sector K n m (cubicRates L r) h (w/((n+1:ℕ):ℝ)) 0 := by
  have he := fixed_eval (K := K) (n := n) (m := m) p h P.rate P.positive.le (fun _ => 1)
  simp only [Weighted.eval_const,mul_one,one_mul] at he
  rw [he,sector]
  refine sum_congr rfl fun z _ => ?_
  rw [canonW,flag,excess_zero,← P.filling]
  split <;> simp

theorem histories_pair (hp : p ≤ K) :
    P.law.eval (fun q => pair q.2) =
      pairTrace (mesh p (m+1) (n+1) h w (cubicRates L r)) /
      symTrace (mesh p (m+1) (n+1) h w (cubicRates L r)) := by
  have he := actual_pair hp n m h w P.rate P.positive.le
  simp only [actual,Weighted.joint_eval,Weighted.positive_eval] at he
  rw [P.law_eval hp]
  refine Eq.trans ?_ he
  refine (P.histories K).eval_congr fun z hz => (spool hp z).eval_congr fun π _ => ?_
  have hw : canonW p (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [expandTip,dite_eq_left (canon_of_ne hw).1]

variable [NeZero K] {D a : ℝ}

def Projected (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (K : ℕ) [NeZero K] (D : ℝ) :=
  2 * (particles L K n m).partition (localRate r w h) univ ≤
    D * (fixedLaw K n m p h P.rate P.positive.le).total

theorem history_sum (f : Finset (Film (Site L) K n m) → Prop) :
    (fixedLaw K n m p h P.rate P.positive.le).eval
      (fun z => flag (f (pieces (cubicGraph L) z))) ≤
      (particles L K n m).massOn (localRate r w h) univ (fun A => flag (f A)) := by
  have he := film_gas (h := h) (t := w/((n+1:ℕ):ℝ)) (supported_traffic _) P.diag
    univ (fun A _ => flag (f A))
  simp only [subset_univ,ite_true] at he
  rw [fixed_eval]
  refine le_trans ?_ he.le
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (flag_nonneg _)
  rw [canonW]
  split
  · exact le_rfl
  exact closedW_nonneg P.rate P.positive.le _

theorem history_bound (hp : p ≤ K) (hv : P.Projected K D)
    (f : Finset (Film (Site L) K n m) → Prop) (ha : 0 ≤ a)
    (hf : (particles L K n m).massOn (localRate r w h) univ (fun A => flag (f A)) ≤
      2 * a * (particles L K n m).partition (localRate r w h) univ) :
    (P.histories K).event (fun z => f (pieces (cubicGraph L) z)) ≤ D*a := by
  rw [histories,Weighted.unit_event,Weighted.event_flag,div_le_iff₀ (P.histories_pos hp)]
  refine (P.history_sum f).trans (hf.trans ?_)
  unfold Projected at hv
  linarith only [mul_le_mul_of_nonneg_right hv ha]

end MeshLaw
end Mott
