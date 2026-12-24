module

public import Winding.ArcPairs
public import Winding.Fee

/-! # Short-arc comparison with the same sparse reservoir as the long-cycle proof -/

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

variable {R : Finset (Port p N M)} {f : Wiring p}

variable [Nonempty ι] [Nonempty V]
  {κ : Type} [DecidableEq κ] {D : Switches κ (Port p N M)}

theorem arc_sampled (hd : Clocked D) (h : Strata A x)
    (ho : ∀ z, ok z → number q.1 z = 1)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*Fintype.card U*Fintype.card (ι × V))
    (hT : (P.card:ℝ) ≤ d * Fintype.card U)
    (b : Toss κ) (hl : ∀ a, (D.run b ^ ((M+1)*(N+1))) (sectionAt (0,0) a) =
      sectionAt (0,0) (q.2 a))
    (E : Finset (Fin p)) (t : ℕ) :
    let m : ℝ := Fintype.card U
    let R := fun w => draw q.1 ok (sectionAt (0,0) : Fin p ↪ Port p N M) (x w)
    m^2 * arcHits E A q ≤ 2 * (m * (1+(unif (ι × V)).eval (fun w =>
      (returns (D.run b) (R w ∪ P) (R w):ℝ))) +
      c * m * (m * (((t:ℝ)+1)*d/p + blindFraction E t q.2))) + 2*m*(m*discarded A ok) := by
  intro m R
  have hs (f : U → U → ℝ) :
      m^2 * (unif U).eval (fun i => (unif U).eval (f i)) = ∑ i, ∑ j, f i j := by
    unfold m
    rw [sq,mul_assoc,unif_sum,mul_sum]
    simp_rw [unif_sum]
  have hu := mul_le_mul_of_nonneg_left (arc_mix h E q) (sq_nonneg m)
  rw [← Weighted.eval_mul] at hu
  simp_rw [hs (fun u v => unsplit E q (x _ u) (x _ v))] at hu
  have hh := (unif (ι × V)).eval_mono fun w _ => pair_charge ho (h.one w) hl P E t
  simp only [Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ (unif_total _),h.cost] at hh
  exact hu.trans (hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (fee_bound hd h ho hc hp hT b E t))
      zero_le_two) le_rfl))

variable [Nonempty U]

theorem arc_conditional (hd : Clocked D) (h : Strata A x)
    (ho : ∀ z, ok z → number n z = 1)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*Fintype.card U*Fintype.card (ι × V))
    (hT : (P.card:ℝ) ≤ d * Fintype.card U) (Q : Weighted (Toss κ))
    (hQ : Q.total = 1) (σ : Toss κ → Wiring p)
    (hl : ∀ b a, (D.run b ^ ((M+1)*(N+1))) (sectionAt (0,0) a) =
      sectionAt (0,0) (σ b a))
    (hr : ∀ w, let T := draw n ok (sectionAt (0,0) : Fin p ↪ Port p N M) (x w)
      Q.eval (fun b => (returns (D.run b) (T ∪ P) T:ℝ)) ≤ Fintype.card U * δ)
    (E : Finset (Fin p)) (t : ℕ) :
    Q.eval (fun b => arcHits E A (n,σ b)) ≤
      2 * (1/(Fintype.card U:ℝ) + δ +
        c * (((t:ℝ)+1)*d/p + Q.eval (fun b => blindFraction E t (σ b))) + discarded A ok) := by
  have he := Q.eval_mono fun b _ =>
    arc_sampled (q := (n,σ b)) hd h ho hc hp hT b (hl b) E t
  simp only [Q.eval_mul,Q.eval_add,Q.const_eval hQ] at he
  have hu := (unif (ι × V)).eval_upper (unif_total _) fun w _ => hr w
  rw [Weighted.eval_swap] at hu
  have hm : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  refine he.trans ?_
  have hi := mul_le_mul_of_nonneg_left hu hm.le
  have hc' : (Fintype.card U:ℝ)^2 * (1/(Fintype.card U:ℝ)) = Fintype.card U := by
    field_simp
  linarith only [hi,hc']

end Mott.Wind
