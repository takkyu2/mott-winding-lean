module

public import Mott.SmallMass

/-! # Averaging over two independent offsets in each of a disjoint family of boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Parcel S}
variable [Nonempty ι] {V : Type} [Fintype V] [Nonempty V] {M : ℕ}

def scatter {ι V S : Type} [DecidableEq S] [Fintype V] (f : ι → V → S) (i : ι) :=
  (unif V).push (f i)

theorem scatter_total {ι V S : Type} [DecidableEq S] [Fintype V] [Nonempty V]
    (f : ι → V → S) (i : ι) : (scatter f i).total = 1 :=
  ((unif V).push_total _).trans (unif_total V)

structure Bench (ι V S : Type) where
  region : ι → Finset S
  left : ι → V → S
  right : ι → V → S
  first : ∀ i u, left i u ∈ region i
  second : ∀ i u, right i u ∈ region i
  apart : ∀ i j, i ≠ j → Disjoint (region i) (region j)

namespace Bench
variable (R : Bench ι V S)

def test (u v : V) (i : ι) : Parcel S :=
  ⟨R.region i,R.left i u,R.right i v,R.first i u,R.second i v⟩

def Good (B : Matrix S S ℝ) (r : ℝ) (a M : ℕ) :=
  (∀ i, (R.region i).card ≤ M) ∧ ∀ u v i, (R.test u v i).Reach B r a

def lhs (i : ι) := scatter R.left i
def rhs (i : ι) := scatter R.right i

def center (k : ℕ) (z : Tip S p × ι) :=
  (unif V).eval fun u => (unif V).eval fun v => (R.test u v z.2).delta k z.1

omit [Fintype S] [Fintype ι] [Nonempty ι] [Nonempty V] in
theorem bilinear (i : ι) (f : S → S → ℝ) :
    (R.lhs i).eval (fun x => (R.rhs i).eval (f x)) =
      (unif V).eval (fun u => (unif V).eval fun v => f (R.left i u) (R.right i v)) := by
  simp only [lhs,rhs,scatter,Weighted.push_eval]

omit [Fintype ι] [Nonempty ι] in
theorem residual (k : ℕ) (z : Tip S p × ι) :
    |z.1.gap k (R.lhs z.2) (R.rhs z.2) - R.center k z| ≤
      2*z.1.budget k (R.lhs z.2) (R.rhs z.2) := by
  rw [← Tip.gap_eq,← Tip.budget_eq (A := R.lhs z.2) (B := R.rhs z.2) _ _ (scatter_total R.left z.2) (scatter_total R.right z.2),
    R.bilinear,R.bilinear,center,← Weighted.eval_mul]
  refine (unif V).eval_close le_rfl fun u _ => ?_
  rw [← Weighted.eval_mul]
  exact (unif V).eval_close le_rfl fun v _ => (R.test u v z.2).delta_error _ _

omit [DecidableEq S] in
theorem average_delta (P : Weighted (Tip S p))
    (hu : ∀ u v, |P.eval (fun q => ∑ i, W i q * (R.test u v i).delta k q)| ≤
        2*δ*Fintype.card ι) :
    |(P.paired (unif ι)).eval (fun z => W z.2 z.1 * R.center k z)| ≤ 2*δ := by
  simp only [center,← Weighted.eval_mul]
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun u _ => ?_
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun v _ => ?_
  rw [Weighted.paired_eval]
  simp only [unif_eval,Weighted.eval_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr (hu u v)

theorem estimate (P : Weighted (Tip S p)) (hK : 0 ≤ K) (hw : ∀ i q, |W i q| ≤ K)
    (hu : ∀ u v, |P.eval (fun q => ∑ i, W i q * (R.test u v i).delta k q)| ≤
        2*δ*Fintype.card ι) :
    |(P.paired (unif ι)).eval
      (fun z => W z.2 z.1 * z.1.gap k (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*K*(P.paired (unif ι)).eval
        (fun z => z.1.budget k (R.lhs z.2) (R.rhs z.2)) := by
  rw [← Weighted.eval_mul]
  refine Weighted.transfer_abs _ (R.average_delta P hu) le_rfl (fun z _ => ?_)
  rw [← mul_sub,abs_mul,mul_comm 2 K,mul_assoc]
  exact mul_le_mul (hw _ _) (R.residual _ _) (abs_nonneg _) hK

end Bench
end Mott
