module

public import Winding.Initial

/-! # Pay the part of a return above the common bound on row levels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
open BoxGrid Chime
open scoped Fin.NatCast
set_option synthInstance.maxSize 512

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}

variable [Fintype ι] (I : Current Y F.machine P c)
  {V : Finset E} {f : E → Point} {D : ℝ} {w : E → ℝ}

def excess (q x : ℝ) := max 0 (x - 2*q)

theorem excess_unit {x : ℝ} (hq : 0 ≤ q) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    excess q x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (by linarith only [hx.2,hq])⟩

theorem Frame.each (h : Frame F ℓ Y P c G) (hl : levelAt I ℓ G i ≤ 2*q)
    (hd : 0 ≤ D) (hs : ℓ.light D V f)
    (hf : ∀ v ∈ V, i ∈ highRows ℓ I G (f v) (w v)) :
    ∑ v ∈ V, (excess q (w v))^2 ≤ ℓ.cost * D * rowDebit I i := by
  choose! g hg using fun v hv => (mem_filter.mp (hf v hv)).2
  have ht : ℓ.light D V (parent H ∘ g) := Sparse.congr hs fun v hv => (hg v hv).1
  refine le_trans ?_ (h.deviation I hd ht fun v hv => (hg v hv).2.1)
  refine sum_le_sum fun v hv => ?_
  unfold excess
  rcases le_total (w v - 2*q) 0 with he|he
  · rw [max_eq_left he,zero_pow (by decide)]; exact sq_nonneg _
  rw [max_eq_right he]
  exact pow_le_pow_left₀ he (sub_le_sub (hg v hv).2.2 hl) _

theorem Frame.high (h : Frame F ℓ Y P c G) (hl : ∀ i, levelAt I ℓ G i ≤ 2*q)
    (hd : 0 ≤ D) (hs : ℓ.light D V f)
    (hf : ∀ v ∈ V, S ≤ (highRows ℓ I G (f v) (w v)).card) :
    S * (∑ v ∈ V, excess q (w v) ^ 2) ≤ ℓ.cost * D * (2*Y.starts.card) := by
  let U := fun i => V.filter (fun v => i ∈ highRows ℓ I G (f v) (w v))
  have hr (i) : ∑ v ∈ U i, excess q (w v) ^ 2 ≤ ℓ.cost * D * rowDebit I i :=
    h.each I (hl i) hd (Sparse.mono hs (filter_subset _ _)) (fun _ hv => (mem_filter.mp hv).2)
  refine le_trans ?_ ((sum_le_sum (s := univ) (fun i _ => hr i)).trans ?_)
  · unfold U; simp only [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf v hv)) (sq_nonneg _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (total_rows I) (mul_nonneg ℓ.nonneg hd)

theorem excess_pay (h : F.Trial ℓ A T) (ha : ∀ X, A X → F.Sound ℓ.B X)
    (hr : RangeOK ℓ C S M) (I : Current (F.search ℓ.B C S T) F.machine P c)
    (bad : Port p N M → Prop)
    (hg : ∀ z ∈ T, ¬bad z → Frame F ℓ (F.search ℓ.B C S T) P c G ∧
      (∀ i, levelAt I ℓ G i ≤ 2*q) ∧ F.reached ℓ C S z c ∧ ℓ.trace G (F.box z))
    (hq : 0 < q) (hs : 0 < S) (hd : 2*(ℓ.cost*ℓ.K) ≤ S*q^2) :
    ∑ z ∈ T, I.inflow z ≤ 3*q*T.card + ∑ z ∈ T, flag (bad z) := by
  have h₁ : ∑ z ∈ T, I.inflow z ≤ ∑ z ∈ T, (2*q + excess q (I.inflow z)) := by
    exact sum_le_sum fun z _ => by unfold excess; linarith only [le_max_right (0:ℝ) (I.inflow z-2*q)]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  suffices hh : ∑ z ∈ T, excess q (I.inflow z) ≤ q*T.card + ∑ z ∈ T, flag (bad z) by
    linarith only [h₁,hh]
  apply pay_exceptions bad (fun z => excess_unit hq.le (I.in_unit z))
  let V := T.filter (fun z => ¬bad z ∧ 0 < excess q (I.inflow z))
  change (∑ z ∈ V, excess q (I.inflow z)) ≤ _
  rcases eq_empty_or_nonempty V with he|he
  · rw [he,sum_empty]; positivity
  obtain ⟨z,hz⟩ := he
  have he' (v) (hv : v ∈ V) := hg v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1
  refine pay_average (filter_subset _ _) hq hs hd ?_
  apply (he' z hz).1.high I (he' z hz).2.1 (Nat.cast_nonneg _)
    (Sparse.mono h.light (filter_subset _ _))
  intro v hv
  have hp := (mem_filter.mp hv).2.2
  simp only [excess,lt_max_iff,lt_self_iff_false,false_or] at hp
  exact h.many ha hr I (mem_filter.mp hv).1 (by linarith only [hp,hq])
    (he' v hv).2.2.1 (he' v hv).2.2.2

end Mott.Wind
