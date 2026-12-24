module

public import Mott.Layout

/-! # Summing the costs of high points over cuts without counting a debit twice -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable [Fintype ι] (I : Current Y F.machine P c)


def highRows (ℓ : Layout H) (I : Current Y F.machine P c)
    (G : ℕ → Point → Prop) (X : Point) (w : ℝ) :=
  univ.filter fun i => ∃ x, parent H x = X ∧ F.sampleAt ℓ Y P c G i x ∧ w ≤ F.value I i x

namespace Ground
variable (h : F.Ground ℓ Y P c G) {V : Finset E} {f : E → Point} {D : ℝ} {w : E → ℝ}

include h

theorem each (hd : 0 ≤ D) (hs : ℓ.light D V f) (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hw : ∀ v ∈ V, 0 ≤ w v)
    (hf : ∀ v ∈ V, i ∈ highRows ℓ I G (f v) (w v)) :
    ∑ v ∈ V, (w v)^2 ≤ ℓ.cost * D * rowDebit I i := by
  choose! q hq using fun v hv => (mem_filter.mp (hf v hv)).2
  have ht : ℓ.light D V (parent H ∘ q) := Sparse.congr hs fun v hv => (hq v hv).1
  exact (sum_le_sum (fun v hv => pow_le_pow_left₀ (hw v hv) (hq v hv).2.2 2)).trans
    (h.row I hd ht hn fun v hv => (hq v hv).2.1)

theorem high (hd : 0 ≤ D) (hs : ℓ.light D V f) (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hw : ∀ v ∈ V, 0 ≤ w v)
    (hf : ∀ v ∈ V, S ≤ (highRows ℓ I G (f v) (w v)).card) :
    S * (∑ v ∈ V, w v ^ 2) ≤ ℓ.cost * D * (2*Y.starts.card) := by
  let U := fun i => V.filter (fun v => i ∈ highRows ℓ I G (f v) (w v))
  have hr (i) : ∑ v ∈ U i, w v ^ 2 ≤ ℓ.cost * D * rowDebit I i :=
    h.each I hd (Sparse.mono hs (filter_subset _ _))
      ((Nat.cast_le.mpr (card_filter_le _ _)).trans hn)
      (fun _ hv => hw _ (mem_filter.mp hv).1) (fun _ hv => (mem_filter.mp hv).2)
  refine le_trans ?_ ((sum_le_sum (s := univ) (fun i _ => hr i)).trans ?_)
  · unfold U; simp only [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf v hv)) (sq_nonneg _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (total_rows I) (mul_nonneg ℓ.nonneg hd)

end Ground
end Atlas
end Mott
