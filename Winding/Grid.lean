module

public import Winding.Tails

/-! # One base box chosen at a common offset in every stratum -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

variable {Ω : Type} {A : Point → Prop} {P : Weighted Ω} {test : Ω → Point → Prop}
  {V U : Finset Point} {k l j n : ℕ} {θ : ℝ}


abbrev BoxDraw (ℓ : Layout H) (l j : ℕ) := ℓ.Index l × Site (ℓ.b^j)

def pickBox (ℓ : Layout H) (l j : ℕ) (w : BoxDraw ℓ l j) (v : ℓ.Offset l j) :=
  child (ℓ.b^j) (ℓ.sub l j w.1 v) w.2

def grid (ℓ : Layout H) (l j : ℕ) (w : BoxDraw ℓ l j) := univ.image (pickBox ℓ l j w)

theorem pick_parent (w : BoxDraw ℓ l j) (v : ℓ.Offset l j) :
    parent (ℓ.b^j) (pickBox ℓ l j w v) = ℓ.sub l j w.1 v := parent_child _ _

theorem pick_inj (w : BoxDraw ℓ l j) : Function.Injective (pickBox ℓ l j w) := by
  intro v v' he
  have hi := congrArg (parent (ℓ.b^j)) he
  rw [pick_parent,pick_parent] at hi
  exact child_inj _ _ hi

theorem grid_size (w : BoxDraw ℓ l j) :
    (grid ℓ l j w).card = Fintype.card (ℓ.Offset l j) := by
  rw [grid,card_image_of_injective _ (pick_inj _),card_univ]

theorem grid_in (h : l ≤ ℓ.d) (h' : j ≤ l) (w : BoxDraw ℓ l j) :
    grid ℓ l j w ⊆ ℓ.blocks := by
  intro X hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  have hb := ℓ.base_pos
  have he := tiles_subset (pow_pos hb j) (pow_pos hb (l-j)) (child_tiles (ℓ.root l w.1) v)
    (child_tiles _ w.2)
  rw [← pow_add,Nat.add_sub_of_le h'] at he
  have hi := tiles_subset (pow_pos hb l) (pow_pos hb (ℓ.d-l)) (ℓ.root_mem l w.1) he
  rw [← pow_add,Nat.add_sub_of_le h] at hi
  exact hi

theorem grid_inj (w : BoxDraw ℓ l j) (hk : k ≤ j) :
    Set.InjOn (parent (ℓ.b^k)) (grid ℓ l j w) := by
  intro x hx y hy he
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v',_,rfl⟩ := mem_image.mp hy
  have hh := congrArg (parent (ℓ.b^(j-k))) he
  rw [parent_extend hk,parent_extend hk,pick_parent,pick_parent] at hh
  rw [child_inj _ _ hh]

theorem grid_light (h : Climb ℓ g u z L) (w : BoxDraw ℓ (212*u) (fine u)) :
    ℓ.light 1 (grid ℓ (212*u) (fine u) w) id := by
  refine sparse_strata ℓ.scale ℓ.growth (grid_inj w le_rfl) ?_ (fine_scale h) le_rfl
  rw [grid_size]
  exact (site_card _).le

def gridAvg (ℓ : Layout H) (l j : ℕ) (w : BoxDraw ℓ l j) (f : Point → ℝ) :=
  (unif (ℓ.Offset l j)).eval fun v => f (pickBox ℓ l j w v)

theorem grid_sum (w : BoxDraw ℓ l j) (f : Point → ℝ) :
    gridAvg ℓ l j w f = (∑ X ∈ grid ℓ l j w, f X)/(grid ℓ l j w).card := by
  rw [gridAvg,unif_eval,grid_size,grid,sum_image (pick_inj w).injOn]

theorem sub_average {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (X : Point) (f : Point → ℝ) :
    (unif (Site (b*c))).eval (fun v => f (child _ X v)) =
      (unif (Site c)).eval (fun j => (unif (Site b)).eval fun i =>
        f (child _ (child _ X j) i)) := by
  simp only [unif_eval,site_card,Nat.cast_pow,Nat.cast_mul,← sum_div,div_div,← sum_tiles,
    sum_tiles_mul hb hc,mul_pow]
  rw [sum_tiles c X]

theorem grid_cover (hj : j ≤ l) (i : ℓ.Index l) (f : Point → ℝ) :
    (unif (Site (ℓ.b^j))).eval (fun v => gridAvg ℓ l j (i,v) f) =
      (unif (Site (ℓ.b^l))).eval fun v => f (child _ (ℓ.root l i) v) := by
  unfold gridAvg
  rw [Weighted.eval_swap]
  have hb := ℓ.base_pos
  have he := sub_average (pow_pos hb j) (pow_pos hb (l-j)) (ℓ.root l i) f
  rw [← pow_add,Nat.add_sub_of_le hj] at he
  exact he.symm

theorem grid_mean (hj : j ≤ l) (hl : l ≤ ℓ.d) (hk : k ≤ ℓ.d) (f : Point → ℝ) :
    (unif (BoxDraw ℓ l j)).eval (fun w => gridAvg ℓ l j w (fun X => f (parent (ℓ.b^k) X))) =
      (ℓ.group k).eval f := by
  rw [unif_prod]
  simp_rw [grid_cover hj]
  have hb := ℓ.base_pos
  have he (m : ℕ) := sub_average (pow_pos hb m) (pow_pos hb (ℓ.d-m)) ℓ.o
    (fun X => f (parent (ℓ.b^k) X))
  have h₁ := he l
  have h₂ := he k
  rw [← pow_add,Nat.add_sub_of_le hl] at h₁
  rw [← pow_add,Nat.add_sub_of_le hk] at h₂
  simp only [parent_child,Weighted.const_eval _ (unif_total _)] at h₂
  rw [Layout.group,Weighted.push_eval]
  exact h₁.symm.trans h₂

end Mott.Wind
