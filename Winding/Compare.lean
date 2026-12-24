module

public import Winding.Candidates

/-! # Central coefficients for every charge intensity -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w f g : Ω → ℝ} {D E : Finset V} {R A B : Finset Ω}
  {p : Ω} {ρ : ℝ} {Q : Ω → ℤ}

variable {k b : ℝ}

theorem intensity_regular (hw : ∀ p, 0 ≤ w p) (hk : 0 < k)
    (hs : ∀ f : Ω → ℝ, (∀ p, |f p| ≤ amt Q p) → F.Small w (fun p => k * f p))
    (hz : F.mean w (fun p => (Q p : ℝ)) D = 0)
    (hsize : ∀ p, F.size p ≤ b → k⁻¹ * (F.ban p).card ≤ 144)
    (ht : F.mean w (F.largeFee k⁻¹ b Q) D ≤ F.mean w (amt Q) D / 4)
    (ha : 0 < F.mean w (amt Q) D) :
    ∃ X Y x, (F.law hw D).Regular (charge Q) X Y 2048
      (Real.sqrt (F.mean w (amt Q) D)) x := by
  let R := F.minuses Q b D
  let a := F.mean w (amt Q) D
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hq : F.Small w (fun p => k * (Q p : ℝ)) :=
    hs (fun p => (Q p : ℝ)) (fun _ => le_rfl)
  have hr : R ⊆ F.objects D := filter_subset _ _
  have hc := F.scaled_budget hk hw hq hr (F.minus_ne (b := b))
  have hl : ∀ p ∈ R, k⁻¹ * (F.ban p).card ≤ 144 :=
    fun p hp => hsize _ (mem_filter.mp hp).2.2
  have hm : ∀ p ∈ R, Q p = -1 := fun _ hp => F.minus_charge hp
  have hd := F.all_slides hw hr hc hm (by norm_num : (1:ℝ) ≤ 144) hl
  refine ⟨count R,F.avail w D R,F.mean w (mark R) D,
    F.all_slides hw hr hc hm (by norm_num) (fun p hp => (hl _ hp).trans (by norm_num)),
    by norm_num, Real.sqrt_pos.2 ha,?_,?_⟩
  · have he : a ≤ 4 * F.mean w (mark R) D := F.mean_minuses hw (inv_pos.mpr hk).le hz ht
    rw [hsq]
    change 0 < a at ha
    linarith
  have hv := F.mean_fee_le hw hsize ht ha.le
  have hvar (f : Ω → ℝ) (hf : ∀ p, |f p| ≤ amt Q p) :
      F.massOn w D (fun A => ((∑ p ∈ A, f p) - F.mean w f D)^2) ≤
        146 * a * (F.law hw D).total :=
    (F.variance_fee hk hw (hs f hf) hf D).trans
      (mul_le_mul_of_nonneg_right hv (F.partition_pos hw _).le)
  have hvq := hvar (fun p => (Q p : ℝ)) (fun _ => le_rfl)
  rw [hz] at hvq
  simp only [sub_zero,← Int.cast_sum] at hvq
  have hvx := hvar (mark R) (F.minus_le Q b D)
  have hx : (F.law hw D).eval (count R) ≤ Real.sqrt a ^ 2 * (F.law hw D).total := by
    unfold count
    rw [law_eval,law_total,hsq,mean_eq _ hw,mul_comm]
    exact mul_le_mul_of_nonneg_right (F.mean_le_mean hw (fun p _ =>
      (le_abs_self _).trans (F.minus_le Q b D p))) (F.partition_pos hw _).le
  refine (hd.scatter_bound (c := 146 * a) (by norm_num) hvq hvx hx).trans
    (mul_le_mul_of_nonneg_right ?_ (F.law hw D).total_nonneg)
  rw [hsq]
  change 0 < a at ha
  linarith

open Weighted

def cutoff : ℝ := 1 + 2 * 2048 * spread 2048

def comparison : ℝ := Real.exp (146 * cutoff ^ 2) +
  spread 2048 * centralCost 2048 + centralCost 2048

theorem cutoff_one : 1 ≤ cutoff := by
  have h := spread_pos (by norm_num : (1:ℝ) ≤ 2048)
  unfold cutoff
  linarith

theorem comparison_parts : Real.exp (146 * cutoff ^ 2) ≤ comparison ∧
    spread 2048 * centralCost 2048 ≤ comparison ∧ centralCost 2048 ≤ comparison := by
  have hs := spread_pos (by norm_num : (1:ℝ) ≤ 2048)
  have hc := centralCost_pos (by norm_num : (1:ℝ) ≤ 2048)
  unfold comparison
  have := mul_pos hs hc
  have := Real.exp_pos (146 * cutoff ^ 2)
  constructor
  · linarith
  constructor <;> linarith

theorem comparison_pos : 0 < comparison :=
  (Real.exp_pos _).trans_le comparison_parts.1

theorem intensity_comparison (hw : ∀ p, 0 ≤ w p) (hk : 0 < k)
    (hs : ∀ f : Ω → ℝ, (∀ p, |f p| ≤ amt Q p) → F.Small w (fun p => k * f p))
    (hz : F.mean w (fun p => (Q p : ℝ)) D = 0)
    (hsize : ∀ p, F.size p ≤ b → k⁻¹ * (F.ban p).card ≤ 144)
    (ht : F.mean w (F.largeFee k⁻¹ b Q) D ≤ F.mean w (amt Q) D / 4)
    (ha : 0 ≤ F.mean w (amt Q) D) {v : ℝ} (hv : 1 ≤ v)
    (hu : F.mean w (amt Q) D ≤ v^2) :
    (∀ q : ℤ, F.coeff w Q D q ≤ comparison * F.coeff w Q D 0) ∧
    F.partition w D ≤ comparison * v * F.coeff w Q D 0 := by
  let a := F.mean w (amt Q) D
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hn := F.coeff_nonneg hw Q D 0
  rcases le_or_gt (Real.sqrt a) cutoff with hl | hl
  · have hd : a ≤ cutoff ^ 2 := hsq.ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2)
    have he := (F.mean_fee_le hw hsize ht ha).trans (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 146))
    have hc := (F.fee_neutral hw hk
      (hs (fun p => (Q p : ℝ)) (fun _ => le_rfl)) D).trans
      (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr he).trans comparison_parts.1) hn)
    refine ⟨fun q => le_trans ?_ hc,hc.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right comparison_pos.le hv) hn)⟩
    exact (F.law hw D).event_le _
  have hp : 1 ≤ Real.sqrt a := cutoff_one.trans hl.le
  have ha' : 0 < a := Real.sqrt_pos.mp (zero_lt_one.trans_le hp)
  have hl' : 2*2048*spread 2048 < Real.sqrt a := by
    unfold cutoff at hl
    linarith
  obtain ⟨X,Y,x,h⟩ := F.intensity_regular hw hk hs hz hsize ht ha'
  refine ⟨fun q => (h.ratio hl' hp q).trans
    (mul_le_mul_of_nonneg_right comparison_parts.2.1 hn), (h.lower hl' hp).trans
    (mul_le_mul_of_nonneg_right ?_ hn)⟩
  have hu' : Real.sqrt a ≤ v := by
    change a ≤ v ^ 2 at hu
    nlinarith [Real.sqrt_nonneg a]
  exact mul_le_mul comparison_parts.2.2 hu' (Real.sqrt_nonneg _) comparison_pos.le

end Mott.Catalogue
