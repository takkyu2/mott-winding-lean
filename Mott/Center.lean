module

public import Mott.Bias

/-! # Centering the full finite-volume charge by a bounded chemical potential -/

@[expose] public section
noncomputable section
open Classical Finset Matrix
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h : ℝ} {G : Vicinity S} {k : Fin (K+1)} {s : ℤ}

theorem Dilute.mean_defects (H : Dilute G K n m B t) (hk : k.val ≠ 1) (hh : |h| ≤ 3/8) :
    Fintype.card S * Real.exp (-elapsed n m t * (atom h k.val + 1/32)) ≤
      (catalog G K n m).mean (closedW B h t) (Catalogue.mark (defects n m k)) univ := by
  let F := catalog G K n m
  have hc := defects_candidates H.hood H.diag hh H.step hk (n := n)
  rw [← defects_card (n := n) (m := m) (S := S) hk]
  refine F.mean_mark_lower (H.nonneg _) hc.sub (Real.exp_pos _).le ?_ (H.cost hh)
  intro p hp
  rw [defect_weight H.diag hp]
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) he _)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hu : ((F.ban p).card:ℝ) ≤ elapsed n m t/32 := by
    have hi := hc.few p hp
    change ((F.ban p).card:ℝ) ≤ _ at hi
    linarith [H.low,Nat.cast_nonneg (α := ℝ) (m+1)]
  linarith

theorem Dilute.sign (H : Dilute G K n m B t) (hs : s = -1 ∨ s = 1)
    (hk : (k.val : ℤ) - 1 = s) :
    0 ≤ s * (catalog G K n m).mean (closedW B (s/8) t) (fun p => (excess p : ℝ)) univ := by
  let F := catalog G K n m
  have hk' : k.val ≠ 1 := by omega
  have hs' : |(s:ℝ)/8| ≤ 3/8 := by rcases hs with rfl|rfl <;> norm_num
  have hu : |-3*(s:ℝ)/8| ≤ 3/8 := by rcases hs with rfl|rfl <;> norm_num
  have he := F.mean_error (D := univ) (f := Catalogue.mark (defects n m k))
    (s := (s:ℝ)) (g := fun p => (excess p : ℝ))
    (H.nonneg (s/8)) (H.nonneg (-3*s/8)) (Real.exp_pos (-15 * elapsed n m t / 32)).le
    (H.bias_point hs hk) (F.light_total H.hood (H.nonneg _) (H.small _ hu) univ)
  have hstat := H.mean_defects hk' hs'
  have ha : atom ((s:ℝ)/8) k.val = 3/8 := by
    have e : (k.val:ℝ) - 1 = s := by exact_mod_cast hk
    rw [atom,e]
    rcases hs with rfl|rfl <;> norm_num
  rw [ha] at hstat
  have hsize : Real.exp (-15 * elapsed n m t / 32) *
      (((univ : Finset (Cell S m)).card) : ℝ) ≤
      Fintype.card S * Real.exp (-elapsed n m t * (3/8+1/32)) := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← mul_assoc,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hi : ((m+1:ℕ):ℝ) ≤ Real.exp (elapsed n m t / 16) := by
      linarith [H.low,Nat.cast_nonneg (α := ℝ) (m+1), Real.add_one_le_exp (elapsed n m t/16)]
    refine (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  change _ ≤ _ * F.mean _ _ _
  change _ ≤ F.mean _ _ _ at hstat
  linarith

theorem Dilute.continuous_mean (H : Dilute G K n m B t) :
    Continuous fun h => (catalog G K n m).mean (closedW B h t)
      (fun p => (excess p : ℝ)) univ := by
  have hc (p : Film S K n m) : Continuous (fun h => closedW B h t p) := by
    have he : (fun h => closedW B h t p) = (fun h => closedW B 0 t p *
        Real.exp (elapsed n m t * (h-0) * excess p)) := funext fun _ => closed_shift B 0 _ _ _
    rw [he]; fun_prop
  have hp (A : Finset (Film S K n m)) : Continuous (fun h => ∏ p ∈ A, closedW B h t p) :=
    continuous_finsetProd _ fun p _ => hc p
  refine Continuous.div ?_ ?_ (fun h =>
    (Catalogue.partition_pos (catalog G K n m) (H.nonneg h) univ).ne')
  · exact continuous_finsetSum _ fun A _ => (hp A).mul continuous_const
  · exact continuous_finsetSum _ fun A _ => hp A

theorem Dilute.center (H : Dilute G K n m B t) (hk : 2 ≤ K) :
    ∃ h : ℝ, |h| ≤ 1/8 ∧ (catalog G K n m).mean (closedW B h t)
      (fun p => (excess p : ℝ)) univ = 0 := by
  have h1 := H.sign (s := -1) (k := ⟨0,by omega⟩) (.inl rfl) (by norm_num)
  have h2 := H.sign (s := 1) (k := ⟨2,by omega⟩) (.inr rfl) (by norm_num)
  norm_num only [Int.cast_neg,Int.cast_one,one_mul,neg_mul,neg_div,neg_nonneg] at h1 h2
  obtain ⟨h,hh,he⟩ := intermediate_value_Icc (show -(1/8:ℝ) ≤ 1/8 by norm_num)
    H.continuous_mean.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h1,h2⟩)
  exact ⟨h,abs_le.mpr hh,he⟩

end Mott
