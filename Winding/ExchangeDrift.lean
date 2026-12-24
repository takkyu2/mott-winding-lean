module

public import Winding.PathDevice
public import Winding.Tests

/-! # Uniform balance for a prescribed transposition of two singly occupied endpoints -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}

variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Parcel S}
  {C : LabelKernel S p} {b δ : ℝ} {m l : ℕ}

omit [Fintype ι] in
theorem operations (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (hx : ∀ i, (F i).Reach B r a)
    (hb : ∀ x y, 0 ≤ B x y) (hd : ∀ x, B x x = 0) (hrv : ∀ x y, B x y = B y x)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : 0 < u) (hw : u ≤ 1)
    (hc : 1 ≤ c*t) (hs : c*t ≤ 2) (hk : u ≤ k*r^2)
    (hn : ∀ x y, 0 ≤ C x y) (he : Anonymous C)
    (hH : ((u/128)^(2*a))⁻¹ ≤ H) :
    Operations (opening (duration a c k) (slice_nonneg h hb ht) hn).unit Prod.fst
      (fun i => (F i).act) (fun i => (exchange (F i) p (duration a c k) B h t).take)
      (fun i => (exchange (F i) p (duration a c k) B h t).give) H := by
  have hp : 0 < (u/128)^(2*a) := by positivity
  refine Device.operations rfl (le_trans (by positivity) hH) ?_
    (fun i j hij => separate (ha i j hij) B h t _) (fun i => (F i).act_rev)
    (fun i j hij => act_commute (ha i j hij))
  intro i
  have hl := path_price (hx i) hb hd hrv ht hr hu.le hw hc hs hk h
  exact correct hb hd ht hn he (hp.trans_le hl) ((inv_anti₀ hp hl).trans hH)

theorem missed (D : Parcel S) (B : Matrix S S ℝ) (h t : ℝ)
    {N : Tip S p → ℝ} (hn : unitSteps N) (z : Strip S p T) {v : ℝ} (hv : |v| ≤ b) :
    |v * incrementAt N D z.1 - (exchange D p T B h t).take z * v * incrementAt N D z.1| ≤
      b * flag (¬Clean D.region z) := by
  have hb := (abs_nonneg v).trans hv
  by_cases hq : D.Active z.1.1
  · simp only [exchange,Device.take,hq,true_and]
    by_cases hc : Clean D.region z
    · rw [flag_one hc,one_mul,sub_self,abs_zero]
      exact mul_nonneg hb (flag_nonneg _)
    rw [flag_one hc,flag_zero hc,zero_mul,zero_mul,sub_zero,mul_one,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hn D z.1)).trans hv
  have he : incrementAt N D z.1 = 0 := by simp [incrementAt,Parcel.act,Parcel.op,hq]
  rw [he,mul_zero,mul_zero,sub_self,abs_zero]
  exact mul_nonneg hb (flag_nonneg _)

open Economy
variable [NeZero L]

theorem exchange_drift {F : ι → Parcel (Site L)} {W : ι → Tip (Site L) (L^3) → ℝ}
    (P : MeshLaw (L^3) J (cubicRates L r) h t)
    (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (hx : ∀ i, (F i).Reach (cubicRates L r) r a)
    (hr : 0 < r) (hv : Light L r t) (hb : 1 ≤ t*J*r^2)
    (hu : 0 < u) (hw : u ≤ 1) (hc : 1 ≤ c*t) (hs : c*t ≤ 2) (hk : u ≤ k*r^2)
    (ht : duration a c k ≤ J) (hH : ((u/128)^(2*a))⁻¹ ≤ H)
    (hW : Sway (fun i => (F i).act) W b m)
    {N : Tip (Site L) (L^3) → ℝ} (hn : unitSteps N)
    (hN : ∀ q, |N q| ≤ ((L^3:ℕ):ℝ)/l) (hd : 0 ≤ δ)
    (h₁ : (((L^3:ℕ):ℝ) / l)^2 * Operations.cost H b m ≤ δ^2 * Fintype.card ι)
    (h₂ : b * lostCost r t (duration a c k) (L^3) ≤ δ*Fintype.card ι) :
    |P.law.eval (fun q => ∑ i, W i q * incrementAt N (F i) q)| ≤ 2*δ*Fintype.card ι := by
  let Q := P.strip (duration a c k)
  have op := operations ha hx P.rate P.diag (reciprocal L r) P.positive.le hr.le hu hw hc hs hk
    (h := h) (P.pos (J-duration a c k)) ((slice_anonymous _ _ _ _).pow _) hH
  have hf := op.drift hW (P.strip_mass ht) hN hd h₁
  have hq : Q.eval (fun z => b * ∑ i, flag (¬Clean (F i).region z)) ≤ δ*Fintype.card ι := by
    rw [Q.eval_mul]
    exact (mul_le_mul_of_nonneg_left (expense_mean ha P hr hv hb ht) hW.positive).trans h₂
  rw [← P.strip_eval ht,two_mul,add_mul]
  refine Q.transfer_abs hf hq (fun z _ => ?_)
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    missed (F i) _ h t hn z (hW.bound i z.1))

theorem paired_test {M : ℕ} (P : MeshLaw (L^3) J (cubicRates L r) h t)
    (hr : 0 < r) (hv : Light L r t) (hb : 1 ≤ t*J*r^2)
    (hu : 0 < u) (hw : u ≤ 1) (hc : 1 ≤ c*t) (hs : c*t ≤ 2) (hk : u ≤ k*r^2)
    (ht : duration a c k ≤ J) (hH : ((u/128)^(2*a))⁻¹ ≤ H)
    (hl : 0 < l) (hd : 0 ≤ δ)
    (h₁ : (((L^3:ℕ):ℝ) / l)^2 * Operations.cost H b m ≤ δ^2 * Fintype.card ι)
    (h₂ : b * lostCost r t (duration a c k) (L^3) ≤ δ*Fintype.card ι) :
    TestBound P ι a M l m r b δ :=
  ⟨hl,hd,fun _ _ _ ha hx _ hW hn hN =>
    exchange_drift P ha hx hr hv hb hu hw hc hs hk ht hH hW hn hN hd h₁ h₂⟩

end Mott.Wind.Exchange
