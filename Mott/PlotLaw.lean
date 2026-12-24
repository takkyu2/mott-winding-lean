module

public import Mott.Extract

/-! # Physical averages in a padded subcube -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid
namespace Atlas.Layout

variable {H l j : ℕ} {ℓ : Layout H} [NeZero L] {x y : Point}
variable {A : Point → Prop}

def whole (ℓ : Layout H) (L : ℕ) [NeZero L] :=
  boxLaw L (ℓ.sideAt ℓ.d) ℓ.o

def group (ℓ : Layout H) (k : ℕ) :=
  (unif (ℓ.Index k)).push (ℓ.root k)

def space (ℓ : Layout H) := (ℓ.sideAt ℓ.d:ℝ)^3

def factor (ℓ : Layout H) (l k : ℕ) := ((ℓ.b^(l-k):ℕ):ℝ)^3

def vacancy (ℓ : Layout H) (A : Point → Prop) (k : ℕ) :=
  (ℓ.group k).eval fun X => flag (¬ ℓ.held A k X)

theorem space_pos (ℓ : Layout H) : 0 < ℓ.space := by
  unfold space; have := ℓ.side_pos ℓ.d; positivity

theorem factor_nonneg (ℓ : Layout H) (l k : ℕ) : 0 ≤ ℓ.factor l k := by
  unfold factor; positivity

theorem whole_total (ℓ : Layout H) (L : ℕ) [NeZero L] :
    (ℓ.whole L).total = 1 := boxLaw_total _ _ _

theorem group_total (ℓ : Layout H) (k : ℕ) :
    (ℓ.group k).total = 1 := ((unif _).push_total _).trans (unif_total _)

theorem group_eval (ℓ : Layout H) (k : ℕ) (f : Point → ℝ) :
    (ℓ.group k).eval f = (∑ X ∈ ℓ.nodes k, f X) / ((ℓ.b^(ℓ.d-k):ℕ):ℝ)^3 := by
  simp only [group,Weighted.push_eval,unif_eval,nodes,sum_tiles,Index,site_card,Nat.cast_pow]
  rfl

theorem whole_eval (ℓ : Layout H) (L : ℕ) [NeZero L] (f : Site L → ℝ) :
    (ℓ.whole L).eval f = (∑ x ∈ ℓ.plot, f (wrap L x)) / ℓ.space :=
  boxLaw_eval _ _ _ _

theorem zoned.parent_eval (hz : ℓ.zoned L) (hk : k ≤ ℓ.d) (f : Point → ℝ) :
    (ℓ.whole L).eval (fun s => f (BoxGrid.parent (ℓ.sideAt k) (coords s))) =
      (ℓ.group k).eval f := by
  rw [whole,← area_plot L hk,group,Weighted.push_eval]
  refine (unif _).eval_congr fun i _ => ?_
  rw [area,boxLaw,Weighted.push_eval,← (unif (Site (ℓ.sideAt k))).const_eval
    (unif_total _) (f _)]
  refine (unif _).eval_congr fun w _ => ?_
  rw [inside,hz.unwrap (root_plot hk i (child_tiles _ w)),parent_child]

theorem zoned.bottom (hz : ℓ.zoned L) (f : Point → ℝ) :
    (ℓ.whole L).eval (fun s => f (parent H (coords s))) =
      (ℓ.group 0).eval f := by
  simpa only [sideAt,pow_zero,mul_one] using hz.parent_eval (Nat.zero_le ℓ.d) f

theorem amplify (L : ℕ) [NeZero L] (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (v : ℓ.Offset l k) {f : Site L → ℝ} (hf : ∀ s, 0 ≤ f s) :
    (unif (ℓ.Index l)).eval (fun i => (ℓ.small L l k v i).eval f) ≤
      ℓ.factor l k * (ℓ.whole L).eval f := by
  rw [whole,← area_plot L hl,← Weighted.eval_mul]
  refine (unif _).eval_mono fun i _ => ?_
  rw [area_mosaic L hk ℓ i f,show ℓ.factor l k = Fintype.card (ℓ.Offset l k) by
    unfold Offset; rw [site_card,Nat.cast_pow]; rfl,unif_sum]
  exact single_le_sum (fun w _ => (ℓ.small L l k w i).eval_nonneg fun s _ => hf s)
    (mem_univ v)

theorem zoned.reserve (hz : ℓ.zoned L) (A : Point → Prop) :
    (ℓ.whole L).eval (fun s => flag (parent H (coords s) ∈ reservoir ℓ A)) ≤
      ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3 := by
  rw [hz.bottom (fun X => flag (X ∈ reservoir ℓ A)),group_eval,Nat.sub_zero,flag_count]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact (card_le_card fun _ h => (mem_filter.mp h).2).trans (reservoir_le _ _)

theorem zoned.loss (hz : ℓ.zoned L) (A : Point → Prop) :
    (ℓ.whole L).eval (fun s => flag (¬ℓ.useful A (parent H (coords s)))) =
      ℓ.vacancy A 0 := by
  rw [hz.bottom (fun X => flag (¬ℓ.useful A X))]
  exact (ℓ.group 0).eval_congr fun _ _ => by rw [held,spine_zero]; rfl

theorem zoned.discarded (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (A : Point → Prop) :
    Mott.discarded (ℓ.area L l) (ℓ.usable A) ≤
      ℓ.vacancy A 0 + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3 := by
  rw [Mott.discarded,area_plot L hl,← hz.loss A]
  refine le_trans ?_ (add_le_add_right (hz.reserve A) _)
  rw [← Weighted.eval_add]
  refine (ℓ.whole L).eval_mono fun s _ => ?_
  unfold usable flag
  split_ifs <;> norm_num; tauto

end Atlas.Layout
end Mott
