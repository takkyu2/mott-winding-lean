module

public import Mott.Samplers

/-! # Collision lower bound and one-label marginals for a stratified sample -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S U V ι α : Type} [Fintype S] [Fintype U] [Fintype V] [Fintype ι]
  {p : ℕ} [NeZero p] {n : Occ S p} {q : Tip S p} {ok : S → Prop}
  {e : Fin p ↪ α} {f : Perm α} {g : U → S} {T : Finset α}
variable {A : ι → Weighted S} {x : ι × V → U → S} {c d : ℝ}

structure Strata (A : ι → Weighted S) (x : ι × V → U → S) : Prop where
  inj : ∀ w u w' u', x w u = x w' u' → w = w' ∧ u = u'
  cover : ∀ i f, (A i).eval f =
    (unif V).eval (fun v => (unif U).eval fun u => f (x (i,v) u))

def meetings (A : ι → Weighted S) (k : ℕ) (q : Tip S p) :=
  (unif ι).eval fun i => q.cross k (A i) (A i)

def discarded (A : ι → Weighted S) (ok : S → Prop) :=
  (unif ι).eval fun i => (A i).eval fun z => flag (¬ ok z)

namespace Strata
variable [DecidableEq α]
open Samplers

omit [Fintype S] [Fintype ι] in
theorem one (h : Strata A x) (w : ι × V) : Function.Injective (x w) :=
  fun u v he => (h.inj w u w v he).2

theorem unique (h : Strata A x) (ho : ∀ z, ok z → number n z = 1)
    (e : Fin p ↪ α) (i : Fin p) :
    (univ.filter fun w => e i ∈ draw n ok e (x w)).card ≤ 1 := by
  refine card_le_one.mpr fun w hw w' hw' => ?_
  obtain ⟨u,hu,he⟩ := mem_draw.mp (mem_filter.mp hw).2
  obtain ⟨v,hv,he'⟩ := mem_draw.mp (mem_filter.mp hw').2
  have heq := congrArg (place n) (e.injective (he.trans he'.symm))
  rw [place_resident (ho _ hu),place_resident (ho _ hv)] at heq
  exact (h.inj _ _ _ _ heq).1

variable [Nonempty ι] [Nonempty V] [Nonempty U]

omit [Nonempty U] in
theorem marginal (h : Strata A x) (ho : ∀ z, ok z → number n z = 1)
    (e : Fin p ↪ α) (i : Fin p)
    (hc : (p:ℝ) ≤ c*Fintype.card U*Fintype.card (ι × V)) :
    (unif (ι × V)).event (fun w => e i ∈ draw n ok e (x w)) * p ≤ c * Fintype.card U := by
  have hu := h.unique ho e i
  rw [Weighted.event,unif_eval,div_mul_eq_mul_div,
    div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have hv : (∑ w, if e i ∈ draw n ok e (x w) then (1:ℝ) else 0) ≤ 1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hu
  refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (Nat.cast_nonneg _) hv).trans hc)
  refine congrArg (· * (p:ℝ)) (sum_congr rfl fun w _ => ?_)
  split <;> simp_all

omit [Fintype ι] [Nonempty U] [Nonempty ι] in
theorem mix (h : Strata A x) (q : Tip S p) (i : ι) (k : ℕ) :
    q.cross k (A i) (A i) ≤ (unif V).eval fun v =>
      (unif U).eval fun u => (unif U).eval fun u' => q.coupled k (x (i,v) u) (x (i,v) u') := by
  let R := fun v => (unif U).push (x (i,v))
  have he (f : S → ℝ) : (A i).eval f = (unif V).eval fun v => (R v).eval f := by
    simp only [R,Weighted.push_eval,h.cover]
  simpa only [Tip.cross,R,Weighted.push_eval] using q.cross_mix k (unif_total V) he

omit [Fintype S] [Nonempty U] [Nonempty ι] [Nonempty V] in
theorem cost (h : Strata A x) (ok : S → Prop) :
    (unif (ι × V)).eval (fun w => ∑ u, flag (¬ok (x w u))) =
      Fintype.card U * discarded A ok := by
  rw [unif_prod,discarded]
  simp only [h.cover,← (unif ι).eval_mul,← (unif V).eval_mul,unif_sum]

omit [Nonempty U] [Nonempty ι] in
theorem lower (h : Strata A x) (ho : ∀ z, ok z → number q.1 z = 1)
    (hs : SectionOf f q.2 e) (k : ℕ) :
    (Fintype.card U : ℝ)^2 * meetings A k q ≤
      (unif (ι × V)).eval (fun w => collisions f (draw q.1 ok e (x w))) +
        2 * (Fintype.card U:ℝ)^2 * discarded A ok := by
  have hu := (unif ι).eval_mono fun i _ => h.mix q i k
  have hv := mul_le_mul_of_nonneg_left hu (sq_nonneg (Fintype.card U:ℝ))
  have he (f : U → U → ℝ) :
      (Fintype.card U:ℝ)^2 * (unif U).eval (fun a => (unif U).eval (f a)) =
        ∑ a, ∑ b, f a b := by
    rw [sq,mul_assoc,unif_sum,mul_sum]
    simp_rw [unif_sum]
  conv_rhs at hv =>
    rw [← (unif ι).eval_mul]
    arg 2
    ext i
    rw [← (unif V).eval_mul]
    arg 2
    ext v
    rw [he (fun u u' => q.coupled k (x (i,v) u) (x (i,v) u'))]
  have hh := (unif (ι × V)).eval_mono fun w _ => paid ho (h.one w) hs k
  rw [Weighted.eval_add,Weighted.eval_mul,h.cost ok,unif_prod] at hh
  refine hv.trans (hh.trans_eq ?_)
  ring

end Strata
end Mott
