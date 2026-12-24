module

public import Winding.InsideEnergy

/-! # Exact change of variables on the physical labelled strip with no dependence on r in the rate bound -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}

variable [NeZero p] {w : Occ S p} {f g : S → S} {l m : Config S p}
  {d : Path S T}


omit [NeZero p] in
theorem starts_inside (hd : d ∈ paths D T) (j : Fin T) :
    Inside D.region (Steps.start id d j) := by
  rw [Steps.start]
  generalize j.castSucc = l
  cases l using Fin.cases with
  | zero => exact inside_id _
  | succ l => exact (in_paths.mp hd).1 l

theorem path_weight (hc : Clean D.region z) (hd : d ∈ paths D T)
    (hB : ∀ x, B x x = 0) (h t : ℝ) :
    Steps.weight (slice p h B t) (place z.1.1) (placePath D d z).2 =
      value D B h t d * Steps.weight (slice p h B t) (place z.1.1) z.2 := by
  rw [value,Steps.weight,Steps.weight,Steps.weight,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Steps.start,placePath_step]
  exact local_slice hc.1 (hc.at_step j.castSucc) (hc.2 j) (starts_inside hd j)
    ((in_paths.mp hd).1 j) hB h t

def exchange (D : Parcel S) (p T : ℕ) [NeZero p] (B : Matrix S S ℝ) (h t : ℝ) :
    Device (Strip S p T) (Path S T) where
  menu := paths D T
  mass d := value D B h t d / mass D B h t T
  put := placePath D
  input z := D.Active z.1.1 ∧ Clean D.region z
  rate _ := (mass D B h t T)⁻¹

variable {C : LabelKernel S p}

theorem exact_change (ha : D.Active z.1.1) (hq : Clean D.region z) (hd : d ∈ paths D T)
    (hb : ∀ x y, 0 ≤ B x y) (hB : ∀ x, B x x = 0) (ht : 0 ≤ t) (h : ℝ)
    (hc : ∀ x y, 0 ≤ C x y) (he : Anonymous C) :
    (opening T (slice_nonneg h hb ht) hc).unit.w (placePath D d z) *
        (exchange D p T B h t).rate (placePath D d z) =
      (exchange D p T B h t).mass d * (opening T (slice_nonneg h hb ht) hc).unit.w z := by
  have hs : C (Steps.finish (place z.1.1) (placePath D d z).2)
      (place z.1.1 ∘ (placePath D d z).1.2) =
      C (Steps.finish (place z.1.1) z.2) (place z.1.1 ∘ z.1.2) := by
    rw [finish_path ha hq hd]
    exact he _ (place z.1.1 ∘ z.1.2) (D.op z.1.1)
  simp only [exchange,Weighted.unit,opening,placePath_occ]
  rw [hs,path_weight hq hd hB]
  ring

theorem correct (hb : ∀ x y, 0 ≤ B x y) (hB : ∀ x, B x x = 0)
    (ht : 0 ≤ t) (hc : ∀ x y, 0 ≤ C x y) (he : Anonymous C)
    (hp : 0 < mass D B h t T) (hr : (mass D B h t T)⁻¹ ≤ H) :
    (exchange D p T B h t).Correct (opening T (slice_nonneg h hb ht) hc).unit Prod.fst D.act H where
  norm := by
    simp only [exchange,← sum_div]
    exact div_self hp.ne'
  rev d _ := placePath_rev D d
  show_act _ _ _ _ := rfl
  change d hd z hz := exact_change hz.1 hz.2 hd hb hB ht h hc he
  bound d _ z _ := by
    change |(mass D B h t T)⁻¹| ≤ H
    rwa [abs_of_pos (inv_pos.mpr hp)]
  unique d hd e he z hz hz' := placePath_unique hd he hz.2 hz'.2

theorem separate (ha : Disjoint D.region E.region) (B : Matrix S S ℝ) (h t : ℝ) (T : ℕ) :
    (exchange D p T B h t).Apart (exchange E p T B h t) where
  commute _ hd _ he := placePath_commute ha hd he
  input d hd z := by simp only [exchange,placePath_occ,clean_iff ha (show d ∈ paths D T from hd)]
  rate _ _ _ := rfl

end Mott.Wind.Exchange
