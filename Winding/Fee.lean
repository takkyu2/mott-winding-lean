module

public import Winding.ArcCharge

/-! # Averaging the two exceptional sets over a stratified cut -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
open Samplers
set_option synthInstance.maxSize 512

variable {S U V ι α : Type} [Fintype S] [Fintype U] [Fintype V] [Fintype ι]
  {p : ℕ} [NeZero p] {n : Occ S p} {q : Tip S p} {ok : S → Prop}
  {e : Fin p ↪ α} {g : U → S} {T : Finset α}
  {A : ι → Weighted S} {x : ι × V → U → S} {c d : ℝ} {δ : ℝ}

variable {N M t : ℕ} {E : Finset (Fin p)}
  {P : Finset (Port p N M)} {F : Perm (Port p N M)}

omit [NeZero p] in
theorem total_cut {κ : Type} [DecidableEq κ] {D : Switches κ (Port p N M)}
    (h : Clocked D) (b : Toss κ) (P : Finset (Port p N M)) (t : ℕ) :
    (∑ i : Fin p, flag (sectionAt (0,0) i ∈ cutShadow (D.run b) t P)) ≤
       ((t:ℝ)+1)*P.card := by
  let Q := cutShadow (D.run b) t P
  have he (i : Fin p) :
      flag (sectionAt (0,0) i ∈ Q) = if sectionAt (0,0) i ∈ Q then (1:ℝ) else 0 := by
    by_cases hi : sectionAt (0,0) i ∈ Q <;> simp [flag,hi]
  change ∑ i, flag (sectionAt (0,0) i ∈ Q) ≤ _
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hc : (univ.filter fun i => sectionAt (0,0) i ∈ Q).card ≤ Q.card :=
    card_le_card_of_injOn (sectionAt (0,0)) (fun _ hi => (mem_filter.mp hi).2)
      ((sectionAt (0,0)).injective.injOn)
  exact_mod_cast hc.trans (shadow_cut h b t P)

theorem sampled_sum [DecidableEq α] (n : Occ S p) (e : Fin p ↪ α) (ok : S → Prop)
    (g : U → S) (b : α → ℝ) :
    ∑ z ∈ draw n ok e g, b z = ∑ i, b (e i) * flag (e i ∈ draw n ok e g) := by
  have hi (z : α) : b z * flag (z ∈ draw n ok e g) =
      if z ∈ draw n ok e g then b z else 0 := by
    by_cases h : z ∈ draw n ok e g <;> simp [flag,h]
  rw [← sum_image (s := univ) (f := fun z => b z * flag (z ∈ draw n ok e g)) e.injective.injOn]
  simp only [hi,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (draw_section _ _ _ _)]

variable [Nonempty ι] [Nonempty V]

theorem sampled_bound [DecidableEq α] (h : Strata A x)
    (ho : ∀ z, ok z → number n z = 1) (e : Fin p ↪ α)
    (hp : (p:ℝ) ≤ c*Fintype.card U*Fintype.card (ι × V)) (b : α → ℝ) (hb : ∀ z, 0 ≤ b z) :
    (unif (ι × V)).eval (fun w => ∑ z ∈ draw n ok e (x w), b z) ≤
      c * Fintype.card U * ((∑ i, b (e i)) / p) := by
  simp only [sampled_sum,Weighted.eval_sum,Weighted.eval_mul]
  have hpos : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [← mul_div_assoc,le_div_iff₀ hpos,sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc,mul_comm (c * _)]
  exact mul_le_mul_of_nonneg_left (h.marginal ho e i hp) (hb _)

theorem fee_bound {κ : Type} [DecidableEq κ] {D : Switches κ (Port p N M)}
    (hd : Clocked D) (h : Strata A x) (ho : ∀ z, ok z → number q.1 z = 1)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*Fintype.card U*Fintype.card (ι × V))
    (hT : (P.card:ℝ) ≤ d * Fintype.card U)
    (b : Toss κ) (E : Finset (Fin p)) (t : ℕ) :
    let e := (sectionAt (0,0) : Fin p ↪ Port p N M)
    (unif (ι × V)).eval (fun w => ∑ z ∈ draw q.1 ok e (x w),
      arcFee (D.run b) P E q.2 t (Fintype.card U) z) ≤
        c * Fintype.card U * (Fintype.card U *
          (((t:ℝ)+1)*d/p + blindFraction E t q.2)) := by
  intro e
  refine (sampled_bound h ho e hp (arcFee (D.run b) P E q.2 t (Fintype.card U))
    (fun _ => fee_pos _ _ _)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [blindFraction,unif_eval,Fintype.card_fin,← add_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold arcFee
  rw [sum_add_distrib,← mul_sum,mul_add,sum_comm]
  refine add_le_add ?_ le_rfl
  have he := sum_le_sum (s := P) (fun z _ => total_cut hd b {z} t)
  simp only [card_singleton,Nat.cast_one,mul_one,sum_const,nsmul_eq_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_right hT
    (by positivity : 0 ≤ (t:ℝ)+1)).trans_eq (by ring))

end Mott.Wind
