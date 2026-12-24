module

public import Winding.Truncate
public import Winding.CompareTests

/-! # Local balance for the marked test, using the exact one-swap construction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r Z : ℝ} {D : Parcel S}
  {E : Finset (Fin p)} {F : ι → Parcel S}

variable [Nonempty ι] {V : Type} [Fintype V] [Nonempty V] {M : ℕ}
  {R : Bench ι V S} {η : ℝ}

set_option maxHeartbeats 600000 in
omit [Fintype ι] [Nonempty ι] in
theorem local_difference (R : Bench ι V S) (E : Finset (Fin p)) (k m : ℕ)
    (hz : 0 < Z) (z : Tip S p × ι) :
    |correction E z.1 k m Z (R.lhs z.2) (R.rhs z.2) -
       R.normWeight m Z z.2 z.1 * offsetTest R (countTest E) z| ≤
      Z^2 * ((R.lhs z.2).eval (tollSmall E z.1 k) + (R.rhs z.2).eval (tollSmall E z.1 k)) := by
  let q := z.1
  let X := R.lhs z.2
  let Y := R.rhs z.2
  let coef := R.normWeight m Z z.2 q
  have hi : |coef| ≤ Z^2 := by
    rw [show coef = q.scale m Z X * q.scale m Z Y from rfl,
      abs_of_pos (mul_pos (q.scale_pos _ hz _) (q.scale_pos _ hz _)),sq]
    exact mul_le_mul (q.scale_le _ hz _) (q.scale_le _ hz _) (q.scale_pos _ hz _).le hz.le
  have hc : correction E q k m Z X Y =
      coef * (X.eval fun x => Y.eval fun y => 2*q.coupled k x y - blend E q k x y) := by
    simp only [correction,Tip.scaled,Tip.cross,shine,visible,coef,Bench.normWeight,
      Weighted.eval_sub,Weighted.eval_mul,q,X,Y]
    ring
  rw [hc,← mul_sub,abs_mul]
  refine mul_le_mul hi ?_ (abs_nonneg _) (sq_nonneg _)
  unfold X Y
  rw [R.bilinear,offsetTest]
  let g := tollSmall E q k
  have he : (R.lhs z.2).eval g + (R.rhs z.2).eval g =
      (unif V).eval (fun u => (unif V).eval fun v => g (R.left z.2 u) + g (R.right z.2 v)) := by
    simp only [Bench.lhs,Bench.rhs,scatter,Weighted.push_eval,Weighted.eval_add,
      Weighted.const_eval _ (unif_total _)]
  rw [he]
  exact (unif V).eval_close le_rfl fun u _ =>
    (unif V).eval_close le_rfl fun v _ => increment_error E q k (R.test u v z.2)

theorem corrected (P : MeshLaw p J B h t) (hg : R.Good B r a M)
    (ht : TestBound P ι a M k (2*m) r (Z^2) δ)
    (hz : 0 < Z) (he : (E.card:ℝ) ≤ (p:ℝ)/k)
    {ξ : ℝ} (hξ : 2*δ + Z^2*(ξ+ξ) ≤ η)
    (hl : (P.draw ι).eval (fun z => (R.lhs z.2).eval (tollSmall E z.1 k)) ≤ ξ)
    (hr : (P.draw ι).eval (fun z => (R.rhs z.2).eval (tollSmall E z.1 k)) ≤ ξ) :
    goodCorrection (P.draw ι) E k m Z η R.lhs R.rhs := by
  have hw (i) (q : Tip S p) : |R.normWeight m Z i q| ≤ Z^2 := by
    rw [Bench.normWeight,abs_of_pos (mul_pos (q.scale_pos _ hz _) (q.scale_pos _ hz _)),sq]
    exact mul_le_mul (q.scale_le _ hz _) (q.scale_le _ hz _) (q.scale_pos _ hz _).le hz.le
  have hd := bench_test P hg ht (fun u v =>
    (R.normWeight_uses m Z u v).sway (sq_nonneg _) hw R.apart) (N := countTest E)
      (hitSteps E) (fun _ => (tickets _ _).trans he)
  refine le_trans (Weighted.transfer_abs _ hd ?_ (fun z _ => local_difference R E k m hz z)) hξ
  rw [Weighted.eval_mul,Weighted.eval_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hl hr) (sq_nonneg _)

open Atlas BoxGrid
variable {L l H₀ : ℕ} {ℓ : Layout H₀}

theorem tiny_band [NeZero L] (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) {i : ℕ} (hi : i ≤ l)
    (v : ℓ.Offset l i) (k : ℕ) (q : Tip (Site L) p) (E : Finset (Fin p)) :
    (unif (ℓ.Index l)).eval (fun j => (ℓ.small L l i v j).eval (tollSmall E q k)) ≤
      ℓ.factor l i * ((E.card:ℝ)*k / ℓ.space) := by
  refine (Layout.amplify L hl hi v (f := tollSmall E q k) (fun _ => flag_nonneg _)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (ℓ.factor_nonneg _ _)
  exact (hz.labels (Function.Embedding.refl _) (tiny E q.2 k) q.1).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast tiny_card E q.2 k) ℓ.space_pos.le)

end Mott.Wind
