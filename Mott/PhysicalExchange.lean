module

public import Mott.LoadBound
public import Mott.Device

/-! # Exact change of variables on the labelled Bose–Hubbard mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p T : ℕ} [NeZero p]
  {B : Matrix S S ℝ} {h t r : ℝ} {a c : ℕ} {u : Occ S p} {x y : S}

namespace Parcel
variable {D E : Parcel S} {d e : PathsIn S T} {z : Strip S p T} {i : Fin p}
variable {C : LabelKernel S p} {H : ℝ}

def gate (D : Parcel S) (p T : ℕ) [NeZero p] (B : Matrix S S ℝ) (h t : ℝ) :
    Device (Strip S p T) (PathsIn S T) where
  menu := D.menu T
  mass d := D.raw B t d / D.price B t T
  put := D.put
  input z := D.Active z.1.1 ∧ D.Quiet z ∧ D.load t z ≤ 1
  rate z := Real.exp (t*D.extra h z) / D.price B t T

theorem factor_put (ha : D.Active z.1.1) (hq : D.Quiet z) (hd : d ∈ D.menu T)
    (hB : ∀ x, B x x = 0) (h t : ℝ) :
    Steps.weight (slice p h B t) (place z.1.1) (D.put d z).2 *
        Real.exp (t*D.extra h (D.put d z)) =
      D.raw B t d * Steps.weight (slice p h B t) (place z.1.1) z.2 := by
  have he : Real.exp (-t*action h (D.put d z)) * Real.exp (t*D.extra h (D.put d z)) =
      Real.exp (-t*action h z) := by
    rw [← Real.exp_add,extra_put hq hd]
    congr 1; ring
  rw [← put_occ D d z,factor B h t (D.put d z),put_occ,factor B h t z,
    kinetic_put ha hq hB d,mul_right_comm,he]
  ring

theorem balance (ha : D.Active z.1.1) (hq : D.Quiet z) (hd : d ∈ D.menu T)
    (hb : ∀ x y, 0 ≤ B x y) (hB : ∀ x, B x x = 0) (ht : 0 ≤ t) (h : ℝ)
    (hc : ∀ x y, 0 ≤ C x y) (he : Anonymous C) :
    (opening T (slice_nonneg h hb ht) hc).unit.w (D.put d z) *
        (D.gate p T B h t).rate (D.put d z) =
      (D.gate p T B h t).mass d * (opening T (slice_nonneg h hb ht) hc).unit.w z := by
  have hs : C (Steps.finish (place z.1.1) (D.put d z).2)
      (place z.1.1 ∘ (D.put d z).1.2) =
      C (Steps.finish (place z.1.1) z.2) (place z.1.1 ∘ z.1.2) := by
    rw [finish_put ha hq hd]
    exact he _ (place z.1.1 ∘ z.1.2) (D.op z.1.1)
  simp only [gate,Weighted.unit,opening,put_occ]
  rw [hs,← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_right_comm,
    factor_put ha hq hd hB]
  ring

theorem correct (hb : ∀ x y, 0 ≤ B x y) (hB : ∀ x, B x x = 0)
    (ht : 0 ≤ t) (hh : |h| ≤ 3/8) (ht' : t*T*D.region.card ≤ 1)
    (hc : ∀ x y, 0 ≤ C x y) (he : Anonymous C)
    (hp : 0 < D.price B t T) (hr : Real.exp 6 / D.price B t T ≤ H) :
    (D.gate p T B h t).Correct (opening T (slice_nonneg h hb ht) hc).unit Prod.fst D.act H where
  norm := by
    simp only [gate,← sum_div]
    exact div_self hp.ne'
  rev d _ := D.put_rev d
  show_act _ _ _ _ := rfl
  change d hd z hz := balance hz.1 hz.2.1 hd hb hB ht h hc he
  bound d _ z hz := by
    change |Real.exp (t*D.extra h (D.put d z)) / D.price B t T| ≤ H
    rw [abs_of_pos (div_pos (Real.exp_pos _) hp)]
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (extra_bound hz.1 hz.2.1 hh hz.2.2 ht ht' d)) hp.le).trans hr
  unique d _ e _ z hd he := put_unique (z := z) (d := d) (e := e) hd.1 hd.2.1 he.2.1

theorem apart (ha : Disjoint D.region E.region) (B : Matrix S S ℝ) (h t : ℝ) (T : ℕ) :
    (D.gate p T B h t).Apart (E.gate p T B h t) where
  commute d _ e _ := put_commute ha d e
  input d hd z := by
    simp only [gate,put_occ,quiet_iff ha,load_same ha hd]
  rate d hd z := by simp only [gate,extra_same ha hd]

theorem operations {ι : Type} {D : ι → Parcel S} (ha : ∀ i j, i ≠ j →
    Disjoint (D i).region (D j).region) (hx : ∀ i, (D i).Reach B r a)
    (hb : ∀ x y, 0 ≤ B x y) (hB : ∀ x, B x x = 0)
    (ht : 0 < t) (hh : |h| ≤ 3/8) (hr : 0 < r)
    (ht' : ∀ i, t*(↑(a*c):ℝ)*(D i).region.card ≤ 1)
    (hc : ∀ x y, 0 ≤ C x y) (he : Anonymous C)
    (hk : 0 < c) (hs : c*t*r ≤ 1) (hH : Real.exp 6 / (c*t*r)^(2*a) ≤ H) :
    Operations (opening (a*c) (slice_nonneg h hb ht.le) hc).unit Prod.fst
      (fun i => (D i).act) (fun i => ((D i).gate p (a*c) B h t).take)
      (fun i => ((D i).gate p (a*c) B h t).give) H := by
  have hp : 0 < (c*t*r)^(2*a) := by positivity
  refine Device.operations rfl ((div_pos (Real.exp_pos _) hp).le.trans hH) ?_
    (fun i j hij => apart (ha i j hij) B h t _) (fun i => (D i).act_rev)
    (fun i j hij => act_commute (ha i j hij))
  intro i
  have hl := (hx i).price_le hb ht.le hr.le hs
  exact correct hb hB ht.le hh (ht' i) hc he (hp.trans_le hl)
    ((div_le_div_of_nonneg_left (Real.exp_pos _).le hp hl).trans hH)

end Parcel
end Mott
