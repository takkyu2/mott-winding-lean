module

public import Mott.MeshLaw

/-! # Local balance for the count of long physical cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Parcel S} {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Parcel S}

theorem Weighted.transfer_abs {Ω : Type} (Q : Weighted Ω) {f g l : Ω → ℝ} {a b : ℝ}
    (hf : |Q.eval f| ≤ a) (hl : Q.eval l ≤ b)
    (he : ∀ z ∈ Q.dom, |g z - f z| ≤ l z) : |Q.eval g| ≤ a + b := by
  have hu := (Q.abs_eval (fun z => g z - f z)).trans ((Q.eval_mono he).trans hl)
  rw [Q.eval_sub] at hu
  exact (abs_le.mpr (by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hf
    obtain ⟨h₃,h₄⟩ := abs_le.mp hu
    constructor <;> linarith))

namespace Parcel
def delta (D : Parcel S) (k : ℕ) (q : Tip S p) :=
  numberLong k (D.act q).2 - numberLong k q.2

omit [DecidableEq S] in
theorem delta_zero {q : Tip S p} (hn : ¬D.Active q.1) (k : ℕ) :
    D.delta k q = 0 := by simp [delta,act,op,hn]

omit [DecidableEq S] in
theorem delta_le (D : Parcel S) (k : ℕ) (q : Tip S p) :
    |D.delta k q| ≤ 1 := by
  by_cases ha : D.Active q.1
  · simp only [delta,act,op,ite_eq_left ha]
    exact (exchange_flip _ _ _).count_range ha.ne k
  rw [delta_zero ha k,abs_zero]; exact zero_le_one

theorem delta_missing (D : Parcel S) (B : Matrix S S ℝ) (h : ℝ) (ht : 0 ≤ t)
    (k : ℕ) (z : Strip S p T) {w : ℝ} (hw : |w| ≤ K) :
    |w * D.delta k z.1 - (D.gate p T B h t).take z * w * D.delta k z.1| ≤
      K * D.loss t z := by
  have he : w * D.delta k z.1 = flag (D.Active z.1.1) * w * D.delta k z.1 := by
    by_cases ha : D.Active z.1.1
    · rw [flag_one ha,one_mul]
    rw [delta_zero ha k,mul_zero,mul_zero]
  rw [he,← sub_mul,← sub_mul,abs_mul,abs_mul,mul_comm K]
  exact (mul_le_of_le_one_right (by positivity) (D.delta_le _ _)).trans
    (mul_le_mul (D.missing ht B h z) hw (abs_nonneg _) (add_nonneg (D.churn_pos z) (D.load_pos z ht)))

end Parcel

namespace MeshLaw
variable (P : MeshLaw p J B h t)

theorem swap_drift (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (hx : ∀ i, (F i).Reach B r a) (hr : 0 < r) (hc : 0 < c) (hs : c*t*r ≤ 1)
    (hu : a*c ≤ J) (ht : ∀ i, t*(↑(a*c):ℝ)*(F i).region.card ≤ 1)
    (hH : Real.exp 6 / (c*t*r)^(2*a) ≤ H) (hw : Sway (fun i => (F i).act) W K m)
    (hk : 0 < k) (hd : 0 ≤ δ)
    (h₁ : ((p:ℝ) / k)^2 * Operations.cost H K m ≤ δ^2 * Fintype.card ι)
    (h₂ : K*((hopCost+1)*t*(↑(a*c):ℝ)*p) ≤ δ*Fintype.card ι) :
    |P.law.eval (fun q => ∑ i, W i q * (F i).delta k q)| ≤ 2*δ*Fintype.card ι := by
  let Q := P.strip (a*c)
  let N := fun q : Tip S p => numberLong k q.2
  have hN (q : Tip S p) : |N q| ≤ (p:ℝ)/k := by
    rw [abs_of_nonneg (numberLong_nonneg _ _),le_div_iff₀ (by positivity),mul_comm]
    exact numberLong_le _ _
  have op := Parcel.operations ha hx P.rate P.diag P.positive P.offset hr ht
    (P.pos (J-a*c)) ((slice_anonymous _ _ _ _).pow _) hc hs hH
  have hf := op.drift hw (P.strip_mass hu) hN hd h₁
  have hl : Q.eval (fun z => K*∑ i, (F i).loss t z) ≤ δ*Fintype.card ι := by
    rw [Q.eval_mul]
    exact (mul_le_mul_of_nonneg_left (P.spent ha hu) hw.positive).trans h₂
  rw [← P.strip_eval hu,two_mul,add_mul]
  refine Q.transfer_abs hf hl (fun z _ => ?_)
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => (F i).delta_missing B h P.positive.le k z (hw.bound i z.1))

end MeshLaw
end Mott
