module

public import Mott.Erase

/-! # The effect of deletion on a signed additive statistic -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w f : Ω → ℝ} {D E : Finset V} {A : Finset Ω} {p q : Ω} {x : V}


def mean (w f : Ω → ℝ) (D : Finset V) :=
  F.massOn w D (fun A => ∑ p ∈ A, f p) / F.partition w D

def cost (f : Ω → ℝ) (p : Ω) := |f p| + (F.ban p).card

def Small (w f : Ω → ℝ) : Prop :=
  ∀ D x, ∑ p ∈ F.hits D x, w p * ((1 + |f p|) * F.cost f p) ≤ 1

omit [DecidableEq Ω] [Fintype Ω] in
theorem cost_nonneg (f : Ω → ℝ) (p : Ω) : 0 ≤ F.cost f p := by unfold cost; positivity

omit [DecidableEq Ω] in
theorem small_cost (hw : ∀ p, 0 ≤ w p) (hs : F.Small w f) (D : Finset V) (x : V) :
    ∑ p ∈ F.hits D x, w p * F.cost f p ≤ 1 := by
  refine le_trans (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)) (hs D x)
  exact le_mul_of_one_le_left (F.cost_nonneg _ _) (le_add_of_nonneg_right (abs_nonneg _))

theorem mean_eq (hw : ∀ p, 0 ≤ w p) (f : Ω → ℝ) (D : Finset V) :
    F.massOn w D (fun A => ∑ p ∈ A, f p) = F.partition w D * F.mean w f D :=
  (mul_div_cancel₀ _ (F.partition_pos hw D).ne').symm

theorem mean_formula (hw : ∀ p, 0 ≤ w p) (f : Ω → ℝ) (D : Finset V) :
    F.partition w D * F.mean w f D =
      ∑ p ∈ F.objects D, w p * F.partition w (D \ F.ban p) * f p := by
  rw [← F.mean_eq hw, F.campbell w D (fun p _ => f p)]
  simp only [massOn_const, mul_assoc]

theorem center_eq (hw : ∀ p, 0 ≤ w p) (f : Ω → ℝ) (D : Finset V) (a : ℝ) :
    F.massOn w D (fun A => (∑ p ∈ A, f p) - a) =
    F.partition w D * (F.mean w f D - a) := by
  rw [massOn_sub,mean_eq _ hw,massOn_const,mul_sub]

theorem insert_center (hw : ∀ p, 0 ≤ w p) (f : Ω → ℝ) (hp : p ∈ F.objects D) (a : ℝ) :
    F.massOn w (D \ F.ban p) (fun A => (∑ q ∈ insert p A, f q) - a) =
      F.partition w (D \ F.ban p) * (f p + (F.mean w f (D \ F.ban p) - a)) := by
  rw [mul_add,← F.center_eq hw,← F.massOn_const, ← F.massOn_add]
  exact F.massOn_congr fun A ha => by rw [sum_insert (F.fresh hp ha), add_sub_assoc]

theorem mean_deletion (hw : ∀ p, 0 ≤ w p) (f : Ω → ℝ) (D : Finset V) (x : V) :
    F.partition w D * (F.mean w f D - F.mean w f (D.erase x)) =
      ∑ p ∈ F.hits D x, w p * (F.partition w (D \ F.ban p) *
        (f p + (F.mean w f (D \ F.ban p) - F.mean w f (D.erase x)))) := by
  rw [← F.center_eq hw,F.deletion _ D x,F.center_eq hw, sub_self, mul_zero,zero_add]
  exact sum_congr rfl fun p hp => by rw [F.insert_center hw f (F.mem_hits.mp hp).1]

theorem abs_insert (hw : ∀ p, 0 ≤ w p) {a : ℝ}
    (h : |F.mean w f (D \ F.ban p) - a| ≤ (F.ban p).card) :
    |F.partition w (D \ F.ban p) * (f p + (F.mean w f (D \ F.ban p) - a))| ≤
    F.partition w D * F.cost f p := by
  rw [abs_mul,abs_of_pos (F.partition_pos hw _)]
  exact mul_le_mul (F.partition_mono hw sdiff_subset)
    ((abs_add_le _ _).trans (add_le_add le_rfl h)) (abs_nonneg _) (F.partition_pos hw D).le

theorem mean_shift (hw : ∀ p, 0 ≤ w p) (hs : F.Small w f) (he : E ⊆ D) :
    |F.mean w f D - F.mean w f E| ≤ (D \ E).card := by
  induction D using Finset.strongInductionOn generalizing E with
  | _ D ih =>
    by_cases h : D ⊆ E
    · rw [Subset.antisymm h he,sub_self,abs_zero]; positivity
    obtain ⟨x,hx,hn⟩ := not_subset.mp h
    have hlt := erase_ssubset hx
    have he' : E ⊆ D.erase x :=
      fun y hy => mem_erase.mpr ⟨fun e => hn (e ▸ hy),he hy⟩
    have ho : |F.mean w f D - F.mean w f (D.erase x)| ≤ 1 := by
      apply le_of_mul_le_mul_left _ (F.partition_pos hw D)
      rw [← abs_of_pos (F.partition_pos hw D), ← abs_mul, F.mean_deletion hw,
        abs_of_pos (F.partition_pos hw D), mul_one]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ p ∈ F.hits D x, F.partition w D * (w p * F.cost f p) := by
          refine sum_le_sum fun p hp => ?_
          have hb := F.ban_erase hp
          have hc : (D.erase x) \ (D \ F.ban p) ⊆ F.ban p := by
            intro y hy
            obtain ⟨hy,hh⟩ := mem_sdiff.mp hy
            by_contra hv
            exact hh (mem_sdiff.mpr ⟨(mem_erase.mp hy).2,hv⟩)
          have hi := ih _ hlt hb
          rw [abs_sub_comm] at hi
          have hu := F.abs_insert (p := p) (D := D) hw
            (hi.trans (Nat.cast_le.mpr (card_le_card hc)))
          rw [abs_mul,abs_of_nonneg (hw p),mul_left_comm (F.partition w D)]
          exact mul_le_mul_of_nonneg_left hu (hw p)
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_of_le_one_right (F.partition_pos hw D).le (F.small_cost hw hs _ _)
    have hi := ih _ hlt he'
    refine (abs_sub_le _ (F.mean w f (D.erase x)) _).trans ((add_le_add ho hi).trans ?_)
    have hu : D.erase x \ E = (D \ E).erase x := by ext; simp; tauto
    rw [hu,add_comm,← Nat.cast_add_one,card_erase_add_one (mem_sdiff.mpr ⟨hx,hn⟩)]

theorem second_centered (hw : ∀ p, 0 ≤ w p) (f : Ω → ℝ) (D : Finset V) :
    F.massOn w D (fun A => ((∑ p ∈ A, f p) - F.mean w f D)^2) =
    ∑ p ∈ F.objects D, w p * (f p * (F.partition w (D \ F.ban p) *
      (f p + (F.mean w f (D \ F.ban p) - F.mean w f D)))) := by
  let a := F.mean w f D
  calc
    _ = F.massOn w D (fun A => ∑ p ∈ A, f p * ((∑ q ∈ A, f q) - a)) -
        a * F.massOn w D (fun A => (∑ q ∈ A, f q) - a) := by
      rw [← F.massOn_mul,← F.massOn_sub]
      exact F.massOn_congr fun A _ => by rw [← sum_mul,← sub_mul, sq]
    _ = _ := by
      rw [F.center_eq hw, show F.mean w f D - a = 0 from sub_self _,
        mul_zero,mul_zero,sub_zero,F.campbell w D (fun p A => f p * ((∑ q ∈ A, f q) - a))]
      exact sum_congr rfl fun p hp => by rw [F.massOn_mul,F.insert_center hw f hp]

theorem variance_le (hw : ∀ p, 0 ≤ w p) (hs : F.Small w f) (D : Finset V) :
    F.massOn w D (fun A => ((∑ p ∈ A, f p) - F.mean w f D)^2) ≤
      D.card * F.partition w D := by
  rw [F.second_centered hw]
  calc
    _ ≤ ∑ p ∈ F.objects D, (w p * ((1 + |f p|) * F.cost f p)) * F.partition w D := by
      refine sum_le_sum fun p hp => ?_
      have he : D \ (D \ F.ban p) ⊆ F.ban p := by
        intro y hy
        obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
        by_contra hv
        exact hn (mem_sdiff.mpr ⟨hy,hv⟩)
      have hi := F.mean_shift (D := D) (E := D \ F.ban p) hw hs sdiff_subset
      rw [abs_sub_comm] at hi
      have hu := F.abs_insert (p := p) (D := D) hw
        (hi.trans (Nat.cast_le.mpr (card_le_card he)))
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_of_nonneg (hw p),abs_mul,mul_assoc (w p),
        mul_assoc (1 + |f p|), mul_comm (F.cost f p)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (le_add_of_nonneg_left zero_le_one) hu (abs_nonneg _) (by positivity)) (hw p)
    _ ≤ _ := by
      rw [← sum_mul]
      have hh := F.objects_sum (fun p => mul_nonneg (hw p)
        (mul_nonneg (by positivity : 0 ≤ 1 + |f p|) (F.cost_nonneg f p))) (hs D)
      rw [mul_one] at hh
      exact mul_le_mul_of_nonneg_right hh (F.partition_pos hw _).le

end Mott.Catalogue
