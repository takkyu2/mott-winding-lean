module

public import Mott.Tally
public import Mott.Constrained
public import Mott.RowBound

/-! # Uniform-in-mesh expected number of jumps inside a short interval -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} {A C : LabelKernel S p}
  {B : Matrix S S ℝ} {h t : ℝ}
variable {q : LabelKernel S p} {J : ℕ}

theorem slot_floor (hp : p = Fintype.card S)
    (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (h : ℝ) (J : ℕ) :
    1 ≤ symTrace (slice p h B t ^ J) := by
  let u : Occ S p := ⟨fun _ => 1,by simp [hp]⟩
  have hd : diagonalEnergy h u = 0 := by simp [diagonalEnergy,u,number]
  have hx : 1 ≤ slice p h B t (place u) (place u) := by
    rw [slice_apply,occupation_place,hd,mul_zero,Real.exp_zero,one_mul,parallelStep,of_apply]
    refine one_le_prod₀ fun i _ => ?_
    simp only [ite_true,le_add_iff_nonneg_right]
    exact mul_nonneg ht (hb _ _)
  have ha := entries_pow_nonneg (slice_nonneg (p := p) h hb ht) J
  rw [symTrace_slot ((slice_anonymous _ _ _ _).pow J)]
  refine le_trans ?_ (single_le_sum (fun v _ => sum_nonneg fun σ _ =>
    show 0 ≤ wire _ v v σ from div_nonneg (ha _ _) (Nat.cast_nonneg _)) (mem_univ u))
  rw [wire_sum]
  exact (Steps.wait_le (slice_nonneg h hb ht) hx J).trans
    (single_le_sum (fun y _ => ha (place u) y) (mem_labels.mpr (occupation_place u)))

theorem slot_cap {b : ℝ} (hp : p = Fintype.card S)
    (hh : |h| ≤ 3/8) (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (hr : ∀ x, ∑ y, B x y ≤ b) (J : ℕ) :
    symTrace (slice p h B t ^ J) ≤ Real.exp ((2+t*J*b)*p) := by
  have row (x : Config S p) : ∑ y, slice p h B t x y ≤ Real.exp (p*(t*b)) := by
    have hf (i : Fin p) : ∑ y, leg B t (x i) y ≤ Real.exp (t*b) := by
      simp only [leg,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left (hr _) ht) 1).trans
        (by rw [add_comm]; exact Real.add_one_le_exp _)
    have hu := diagonalEnergy_lower h hh (occupation x)
    rw [← hp,sub_self,zero_div] at hu
    simp only [slice_apply,← mul_sum]
    refine (mul_le_of_le_one_left (sum_nonneg fun y _ => ?_)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hu))).trans ?_
    · rw [parallelStep,Matrix.of_apply]
      exact prod_nonneg fun i _ => leg_nonneg hb ht (x i) (y i)
    change ∑ y : Config S p, ∏ i, leg B t (x i) (y i) ≤ _
    rw [← Fintype.prod_sum (fun i y => leg B t (x i) y)]
    refine (prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg (s := univ) fun y _ => leg_nonneg hb ht (x i) y)
      (fun i _ => hf i)).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]
  have ha := entries_pow_nonneg (slice_nonneg (p := p) h hb ht) J
  have hn : (Fintype.card (Occ S p):ℝ) ≤ Real.exp (2*p) := by
    have hu := occ_card_geom S p
    rw [← hp,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hu
    have h₂ : (2:ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    have hh₂ := pow_le_pow_left₀ zero_le_two h₂ p
    refine hu.trans ((mul_le_mul hh₂ hh₂ (by positivity) (by positivity)).trans_eq ?_)
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1; ring
  rw [symTrace_slot ((slice_anonymous _ _ _ _).pow J)]
  refine (sum_le_sum (s := univ) (fun u _ => show
    ∑ σ, wire (slice p h B t ^ J) u u σ ≤ Real.exp (p*(t*b)) ^ J from ?_)).trans ?_
  · rw [wire_sum]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ha _ _).trans
      (rows_pow (slice_nonneg h hb ht) row J (place u))
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1; ring

def hopCost := 2 + Real.exp 1 * 6

theorem hopCost_pos : 0 < hopCost := by unfold hopCost; positivity

theorem hops_mean (hp : p = Fintype.card S)
    (hh : |h| ≤ 3/8) (hb : ∀ x y, 0 ≤ B x y) (hd : ∀ x, B x x = 0)
    (ht : 0 ≤ t) (hr : ∀ x, ∑ y, B x y ≤ 6) (hu : T ≤ J) (hm : 1 ≤ t*J) :
    (opening T (slice_nonneg (p := p) h hb ht)
      (entries_pow_nonneg (slice_nonneg h hb ht) (J-T))).unit.eval
      (Steps.tally (displaced p S)) ≤ hopCost*t*T*p := by
  have hj : 0 < J := Nat.pos_of_ne_zero fun he => by norm_num [he] at hm
  have hr' (x : S) : ∑ y, (Real.exp 1 • B) x y ≤ Real.exp 1 * 6 := by
    simp only [Matrix.smul_apply,smul_eq_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr x) (Real.exp_pos _).le
  have hb' (x y : S) : 0 ≤ (Real.exp 1 • B) x y :=
    mul_nonneg (Real.exp_pos _).le (hb _ _)
  have hf := slot_floor hp hb ht h J
  have hc := slot_cap hp hh hb' ht hr' J
  refine (tally_bound (slice_nonneg h hb ht) (slice_anonymous _ _ _ _) (slice_anonymous _ _ _ _)
    (displaced_anon _ _) (displaced_exp p h t hd) hu hj (zero_lt_one.trans_le hf)
      (hc.trans (le_mul_of_one_le_right (Real.exp_pos _).le hf))).trans ?_
  rw [div_le_iff₀ (by positivity)]
  unfold hopCost
  have hn := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (T:ℝ)*p by positivity)
  linarith only [hn]

end Mott
