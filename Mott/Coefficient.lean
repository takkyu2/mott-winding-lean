module

public import Mott.Center

/-! # Coefficients of the finite charged gas, uniformly in the mesh size -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

namespace Catalogue
variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w : Ω → ℝ} {D E : Finset V}

def coeff (w : Ω → ℝ) (Q : Ω → ℤ) (D : Finset V) (q : ℤ) :=
  F.massOn w D (fun A => flag (charge Q A = q))

theorem coeff_law (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (D : Finset V) (q : ℤ) :
    F.coeff w Q D q = (F.law hw D).level (charge Q) q := rfl

theorem coeff_nonneg (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (D : Finset V) (q : ℤ) :
    0 ≤ F.coeff w Q D q := (F.law hw D).level_nonneg _ _

theorem coeff_mono (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (hs : D ⊆ E) (q : ℤ) :
    F.coeff w Q D q ≤ F.coeff w Q E q :=
  sum_le_sum_of_subset_of_nonneg (F.bags_mono hs) fun _ _ _ =>
    mul_nonneg (prod_nonneg fun p _ => hw p) (flag_nonneg _)

theorem coeff_zero (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (D : Finset V) :
    1 ≤ F.coeff w Q D 0 := by
  refine le_trans ?_ (single_le_sum
    (f := fun A => (∏ p ∈ A, w p) * flag (charge Q A = 0))
    (fun _ _ => mul_nonneg (prod_nonneg fun p _ => hw p) (flag_nonneg _)) (F.empty_mem D))
  simp [charge,flag]

end Catalogue

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h : ℝ} {G : Vicinity S}

def sector (K n m : ℕ) (B : Matrix S S ℝ) (h t : ℝ) (q : ℤ) :=
  ∑ z : Film S K n m, closedW B h t z * flag (excess z = q)

theorem sector_coeff (hs : Supported G B) (hd : ∀ x, B x x = 0) (q : ℤ) :
    sector K n m B h t q =
    (catalog G K n m).coeff (closedW B h t) excess univ q := by
  have he := film_gas (K := K) (n := n) (m := m) (h := h) (t := t)
    hs hd univ (fun _ k => flag (k=q))
  simpa only [subset_univ,ite_true,sector,Catalogue.coeff,Catalogue.charge] using he

theorem sector_board (K n m : ℕ) (B : Matrix S S ℝ) (h w : ℝ) :
    sector K n m B h (w / ((n+1:ℕ):ℝ)) 0 =
      boardSum K n m (Fintype.card S) B h w glue := by
  unfold sector boardSum
  refine sum_congr rfl fun z _ => ?_
  rw [board_eq,closedW]
  by_cases hz : excess z = 0
  · rw [flag_one hz,ite_eq_left ((excess_zero z).mp hz),mul_one]
  rw [flag_zero hz,ite_eq_right (mt (excess_zero z).mpr hz),mul_zero]

def comparisonScale (m : ℕ) (β : ℝ) := 40 * ((m+1:ℕ):ℝ) + Real.exp β

theorem scale_one (m : ℕ) (β : ℝ) : 1 ≤ comparisonScale m β := by
  unfold comparisonScale; push_cast; linarith [Real.exp_pos β, Nat.cast_nonneg (α := ℝ) m]

def largeEnough (m : ℕ) (β v : ℝ) : Prop :=
  let b := comparisonScale m β
  1 ≤ v ∧ 2*b*Weighted.spread b < v

def compareCost (m : ℕ) (β : ℝ) :=
  let b := comparisonScale m β
  Weighted.spread b * Weighted.centralCost b

theorem compareCost_pos (m : ℕ) (β : ℝ) : 0 < compareCost m β :=
  mul_pos (Weighted.spread_pos (scale_one _ _)) (Weighted.centralCost_pos (scale_one _ _))

theorem Dilute.regular (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
    (hz : (catalog G K n m).mean (closedW B h t) (fun p => (excess p : ℝ)) univ = 0)
    {v : ℝ} (hv : 0 < v) (hv' : v^2 = Fintype.card S) :
    ∃ X Y a, ((catalog G K n m).law (H.nonneg h) univ).Regular (Catalogue.charge excess)
      X Y (comparisonScale m (elapsed n m t)) v a := by
  let k : Fin (K+1) := ⟨0,by omega⟩
  have hk : k.val ≠ 1 := by simp [k]
  let F := catalog G K n m
  let R := defects (S := S) n m k
  have hh' : |h| ≤ 3/8 := by linarith
  have hc := defects_candidates (n := n) H.hood H.diag hh' H.step hk
  have hm := F.small_mark H.hood (H.nonneg _) (H.small _ hh') R
  have hr : (R.card : ℝ) = v^2 := by rw [hv',show R.card = _ from defects_card hk]
  have hd : 9 * ((m+1:ℕ):ℝ) ≤ comparisonScale m (elapsed n m t) := by
    unfold comparisonScale
    linarith [Real.exp_pos (elapsed n m t),Nat.cast_nonneg (α := ℝ) (m+1)]
  refine ⟨_,_,_,F.regular_charge (H.nonneg h) hc ?_ (H.qsmall hh) hm hz hv hr.le hd ?_ ?_⟩
  · intro p hp; rw [defect_charge hp]; simp [k]
  · rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← hv']
    unfold comparisonScale
    nlinarith [mul_nonneg (Real.exp_pos (elapsed n m t)).le (sq_nonneg v)]
  · have he : atom h k.val + 1/32 ≤ 1 := by
      simp [atom,k]; linarith [(abs_le.mp hh).2]
    have ha := H.mean_defects hk hh'
    have hb : 0 ≤ elapsed n m t := by linarith [H.beta]
    rw [hv']
    calc
      _ = Real.exp (elapsed n m t) *
          (Fintype.card S * Real.exp (-elapsed n m t)) := by
        rw [mul_left_comm,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one]
      _ ≤ comparisonScale m (elapsed n m t) * F.mean (closedW B h t) (Catalogue.mark R) univ := by
        refine mul_le_mul (le_add_of_nonneg_left (by positivity)) ?_ (by positivity)
          ((zero_le_one).trans (scale_one _ _))
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (Nat.cast_nonneg _)) ha
        nlinarith [mul_le_mul_of_nonneg_left he hb]

theorem Dilute.sectors (H : Dilute G K n m B t) (hk : 2 ≤ K) (hs : Supported G B)
    {v : ℝ} (hv : largeEnough m (elapsed n m t) v) (hv' : v^2 = Fintype.card S) :
    ∃ h : ℝ, |h| ≤ 1/8 ∧
      (∀ q : ℤ, sector K n m B h t q ≤ compareCost m (elapsed n m t) * sector K n m B h t 0) ∧
      (catalog G K n m).partition (closedW B h t) univ ≤
        Weighted.centralCost (comparisonScale m (elapsed n m t)) * v * sector K n m B h t 0 := by
  obtain ⟨h,hh,hz⟩ := H.center hk
  obtain ⟨X,Y,a,he⟩ := H.regular hh hz (zero_lt_one.trans_le hv.1) hv'
  refine ⟨h,hh,fun q => ?_,?_⟩
  · rw [sector_coeff hs H.diag,sector_coeff hs H.diag]
    exact he.ratio hv.2 hv.1 q
  rw [sector_coeff hs H.diag]
  exact he.lower hv.2 hv.1

end Mott
