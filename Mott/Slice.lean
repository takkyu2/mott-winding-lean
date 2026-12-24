module

public import Mott.Reservoir

/-! # One physical section of the circuit -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {α : Type} {f g : Perm α} {P T E : Finset α} {i j x y a b : α}


variable {N : ℕ} {τ : Wiring N} {u : Fin N ↪ α}

def SectionOf (f : Perm α) (τ : Wiring N) (u : Fin N ↪ α) :=
  ∀ i j, f.SameCycle (u i) (u j) ↔ τ.SameCycle i j

theorem SectionOf.count (hs : SectionOf f τ u) (z : α) (hn : 0 < N) :
    ∑ i, flag (f.SameCycle z (u i)) ≤ (N:ℝ) * largest τ := by
  rw [largest,mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (N:ℝ) ≠ 0)]
  by_cases he : ∃ i, f.SameCycle z (u i)
  · obtain ⟨i,hi⟩ := he
    have hh (j : Fin N) : f.SameCycle z (u j) ↔ τ.SameCycle i j :=
      (show f.SameCycle z (u j) ↔ f.SameCycle (u i) (u j) from
        ⟨hi.symm.trans,hi.trans⟩).trans (hs i j)
    have h : ∑ j, flag (f.SameCycle z (u j)) = ((orbit τ i).card : ℝ) := by
      simp only [hh,flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one,orbit]
    rw [h]
    exact_mod_cast le_sup (f := fun i => (orbit τ i).card) (mem_univ i)
  rw [sum_eq_zero fun i _ => flag_zero (not_exists.mp he i)]
  exact Nat.cast_nonneg _

theorem largest_nonneg (τ : Wiring N) : 0 ≤ largest τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable [DecidableEq α]

theorem overlap_on (f : Perm α) (z : α) (h : T ⊆ univ.image u) :
    overlap f T z = ∑ i, flag (f.SameCycle z (u i)) * flag (u i ∈ T) := by
  have he (i : α) : flag (f.SameCycle z i) * flag (i ∈ T) =
      if i ∈ T then flag (f.SameCycle z i) else 0 := by
    by_cases hi : i ∈ T <;> simp [flag,hi]
  rw [← sum_image (s := univ) (f := fun i => flag (f.SameCycle z i) * flag (i ∈ T))
    u.injective.injOn]
  simp only [he,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h,overlap]

namespace Weighted
variable {Ω : Type} (P : Weighted Ω) {draw : Ω → Finset α} {m c : ℝ}

theorem draw_overlap (hs : SectionOf f τ u) (hn : 0 < N) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hu : ∀ x ∈ P.dom, draw x ⊆ univ.image u)
    (hd : ∀ i, P.event (fun x => u i ∈ draw x) * N ≤ c * m) (z : α) :
    P.eval (fun x => overlap f (draw x) z) ≤ (c*m) * largest τ := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  rw [P.eval_congr (g := fun x => ∑ i, flag (f.SameCycle z (u i)) * flag (u i ∈ draw x))
      (fun x hx => overlap_on f z (hu x hx)),P.eval_sum]
  simp only [P.eval_mul]
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [sum_mul]
  calc
    _ ≤ ∑ i, flag (f.SameCycle z (u i)) * (c*m) := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hd i) (flag_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hs.count z hn) (mul_nonneg hc hm)).trans_eq (by ring)

variable [Finite α]

theorem reservoir (hs : SectionOf f τ u) (hn : 0 < N) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hu : ∀ x ∈ P.dom, draw x ⊆ univ.image u)
    (hd : ∀ i, P.event (fun x => u i ∈ draw x) * N ≤ c * m)
    (hk : ∀ x ∈ P.dom, ((draw x).card : ℝ) ≤ m)
    {d : ℝ} (he : (E.card : ℝ) ≤ d * m) :
    P.eval (fun x => collisions f (draw x)) ≤
      m * P.eval (fun x => (returns f (draw x ∪ E) (draw x) : ℝ)) +
        (c*d*m^2) * largest τ := by
  refine (P.eval_mono (f := fun x => collisions f (draw x))
    (g := fun x => m * (returns f (draw x ∪ E) (draw x) : ℝ) +
      ∑ e ∈ E, overlap f (draw x) e) fun x hx => reservoir_count f _ _ (hk x hx)).trans ?_
  rw [eval_add,eval_mul,eval_sum]
  refine add_le_add le_rfl ?_
  have h := sum_le_sum (s := E) (fun e _ => P.draw_overlap hs hn hc hm hu hd e)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right he (mul_nonneg (mul_nonneg hc hm)
    (largest_nonneg _))).trans_eq (by ring))

end Weighted
end Mott
