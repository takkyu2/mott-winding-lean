module

public import Mott.Averaged
public import Mott.Clipped

/-! # The two forms of local balance used in three dimensions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Parcel S}
variable [Nonempty ι] {V : Type} [Fintype V] [Nonempty V] {M : ℕ}
variable {Z : ℝ} {P : MeshLaw p J B h t} {R : Bench ι V S}

structure Room (n p J a M k m : ℕ) (t r K δ : ℝ) where
  c : ℕ
  H : ℝ
  rate : 0 < r
  width : 0 < c
  jam : c*t*r ≤ 1
  fits : a*c ≤ J
  sites : t*(↑(a*c):ℝ)*M ≤ 1
  price : Real.exp 6 / (c*t*r)^(2*a) ≤ H
  cut : 0 < k
  pos : 0 ≤ δ
  spread : ((p:ℝ)/k)^2 * Operations.cost H K m ≤ δ^2*n
  cost : K*((hopCost+1)*t*(↑(a*c):ℝ)*p) ≤ δ*n

def MeshLaw.draw (P : MeshLaw p J B h t) (ι : Type) [Fintype ι] :=
  P.law.paired (unif ι)

omit [NeZero p] in
theorem MeshLaw.draw_total (P : MeshLaw p J B h t) (ι : Type) [Fintype ι] [Nonempty ι] :
    (P.draw ι).total = 1 := P.law.paired_total P.total (unif_total _)

namespace Bench

theorem Good.estimate (P : MeshLaw p J B h t) (hg : R.Good B r a M)
    (ht : Room (Fintype.card ι) p J a M k m t r K δ)
    (hK : 0 ≤ K) (hw : ∀ i q, |W i q| ≤ K)
    (hs : ∀ u v, Sway (fun i => (R.test u v i).act) W K m) :
    |(P.draw ι).eval (fun z => W z.2 z.1 * z.1.gap k (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*K*(P.draw ι).eval (fun z => z.1.budget k (R.lhs z.2) (R.rhs z.2)) := by
  refine R.estimate P.law hK hw fun u v =>
    P.swap_drift R.apart (hg.2 u v) ht.rate ht.width ht.jam ht.fits (fun i => ?_)
      ht.price (hs u v) ht.cut ht.pos ht.spread ht.cost
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hg.1 i))
    (mul_nonneg P.positive.le (Nat.cast_nonneg _))).trans ht.sites

theorem Good.plain (P : MeshLaw p J B h t) (hg : R.Good B r a M)
    (ht : Room (Fintype.card ι) p J a M k 0 t r 1 δ) :
    |(P.draw ι).eval (fun z => z.1.gap k (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*(P.draw ι).eval (fun z => z.1.budget k (R.lhs z.2) (R.rhs z.2)) := by
  simpa only [one_mul,mul_one] using hg.estimate P ht (W := fun _ _ => 1)
    zero_le_one (fun _ _ => by simp) (fun _ _ => constant_sway _)

def normWeight (R : Bench ι V S) (m : ℕ) (Z : ℝ) (i : ι) (q : Tip S p) :=
  q.scale m Z (R.lhs i) * q.scale m Z (R.rhs i)

omit [Fintype ι] [Nonempty ι] [Nonempty V] in
theorem normWeight_uses (R : Bench ι V S) (m : ℕ) (Z : ℝ) (u v : V) :
    Parcel.Uses (R.test u v) (R.normWeight (p := p) m Z) m := by
  intro i q q' he
  have hu (f : ι → V → S) (hf : ∀ i x, f i x ∈ R.region i) :
      q.scale m Z (scatter f i) = q'.scale m Z (scatter f i) := by
    simp only [Tip.scale,Tip.denom,Tip.density,scatter,Weighted.push_eval]
    have he' : (fun x => q.member m (f i x)) = (fun x => q'.member m (f i x)) :=
      funext fun x => he _ (hf i x)
    rw [he']
  exact congrArg₂ (· * ·) (hu _ R.first) (hu _ R.second)

theorem Good.scaled (P : MeshLaw p J B h t) (hg : R.Good B r a M)
    (ht : Room (Fintype.card ι) p J a M k (2*m) t r (Z^2) δ) (hz : 0 < Z) :
    |(P.draw ι).eval (fun z => z.1.normGap k m Z (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*Z^2*(P.draw ι).eval (fun z => z.1.budget k (R.lhs z.2) (R.rhs z.2)) := by
  have hw (i : ι) (q : Tip S p) : |R.normWeight m Z i q| ≤ Z^2 := by
    rw [normWeight,abs_of_pos (mul_pos (q.scale_pos _ hz _) (q.scale_pos _ hz _)),sq]
    exact mul_le_mul (q.scale_le _ hz _) (q.scale_le _ hz _) (q.scale_pos _ hz _).le hz.le
  simp only [Tip.normGap_eq]
  exact hg.estimate P ht (sq_nonneg _) hw
    fun u v => (R.normWeight_uses m Z u v).sway (sq_nonneg _) hw R.apart

end Bench
end Mott
