module

public import Mott.Routing
public import Mott.Board

/-! # Independent routing on all layers, including the final seam -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}


abbrev Reel (p n m : ℕ) := Fin (m+1) → Fin (n+1) → Wiring p

def turn (π : Reel p n m) : Wiring p := cascade fun j => cascade (π j)

def spool (hp : p ≤ K) (z : Film S K n m) : Weighted (Reel p n m) where
  dom := univ
  w π := ∏ j, ∏ i, routing hp (z j i) (π j i)
  nonneg _ _ := prod_nonneg fun _ _ => prod_nonneg fun _ _ => routing_nonneg _ _ _

@[simp] theorem spool_total (hp : p ≤ K) (z : Film S K n m) : (spool hp z).total = 1 := by
  change (∑ π : Reel p n m, ∏ j, ∏ i, routing hp (z j i) (π j i)) = 1
  rw [← Fintype.prod_sum (fun j (u : Fin (n+1) → Wiring p) =>
    ∏ i, routing hp (z j i) (u i))]
  refine prod_eq_one fun j _ => ?_
  rw [← Fintype.prod_sum (fun i => routing hp (z j i))]
  simp only [routing_total,prod_const_one]

abbrev Rewound (S : Type) (K p n m : ℕ) :=
  Fin (m+1) → Fin (n+1) → Draw S K × Wiring p

def windTogether : Film S K n m × Reel p n m ≃ Rewound S K p n m where
  toFun a j i := (a.1 j i,a.2 j i)
  invFun a := (fun j i => (a j i).1,fun j i => (a j i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def showRecord (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h t : ℝ) :=
  ((packet hp B h t).block n).block m

theorem show_carries (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h t : ℝ) :
    (showRecord hp n m B h t).Carries (fun q => turn (windTogether.symm q).2)
      ((slice p h B t ^ (n+1)) ^ (m+1)) :=
  ((packet_carries hp B h t).block (packet_preserves hp B h t)
    (slice_anonymous p h t B) n).block ((packet_preserves hp B h t).block n)
    ((slice_anonymous p h t B).pow _) m

omit [Fintype S] [DecidableEq S] [Fintype A] in
theorem Record.block_weight (R : Record S A) (z : Fin (m+1) → A) :
    (R.block m).wt z = if R.Match z then ∏ i, R.wt (z i) else 0 := rfl

theorem show_weight (hp : p ≤ K) (B : Matrix S S ℝ) (h t : ℝ)
    (z : Film S K n m) (π : Reel p n m) :
    (showRecord hp n m B h t).wt (windTogether (z,π)) =
      (period K n m B h t).wt z * (spool hp z).w π := by
  have he : ((packet hp B h t).block n).Match (windTogether (z,π)) ↔
      (strip K n B h t).Match z := Iff.rfl
  have hh (j : Fin (m+1)) :
      ((packet hp B h t).block n).wt (windTogether (z,π) j) =
        (strip K n B h t).wt (z j) * ∏ i, routing hp (z j i) (π j i) := by
    have hf : (packet hp B h t).Match (windTogether (z,π) j) ↔ (micro K B h t).Match (z j) :=
      Iff.rfl
    rw [strip,Record.block,Record.block]
    simp only [hf,ite_mul,zero_mul]
    congr 1
    exact prod_mul_distrib
  rw [showRecord,period,Record.block_weight, Record.block_weight]
  simp only [he,hh,prod_mul_distrib,ite_mul,zero_mul]
  rfl

theorem show_part (hp : p ≤ K) (B : Matrix S S ℝ) (h t : ℝ)
    (z : Film S K n m) (π : Reel p n m) (u v : Occ S p) :
    (showRecord hp n m B h t).part u v (windTogether (z,π)) =
      (period K n m B h t).part u v z * (spool hp z).w π := by
  rw [Record.part,Record.part,show_weight,ite_mul,zero_mul]
  rfl

theorem reel_test (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h w : ℝ)
    (u v : Occ S p) (F : Wiring p → ℝ) :
    ∑ π, wire (mesh p (m+1) (n+1) h w B) u v π * F π =
      ∑ z : Film S K n m,
        (period K n m B h (w / ((n+1:ℕ):ℝ))).part u v z *
          (spool hp z).eval (fun π => F (turn π)) := by
  rw [mesh,show_carries hp n m B h _ u v F,← windTogether.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [Weighted.eval,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [symm_apply_apply,show_part,mul_assoc]

end Mott
