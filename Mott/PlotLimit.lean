module

-- Adapted from mott-cycles-3d-lean: charge only shadows on row cuts.

public import Mott.PlotLaw

/-! # The same injective charge for threshold boundaries and short arcs to the reservoir -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} [Fintype ι] [NeZero L] [NeZero p]
  {ε : ℝ} {C : ℕ} {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {s : Site L}
variable {l t j : ℕ}

theorem Layout.zoned.labels (hz : ℓ.zoned L) {E : Type} (e : Fin p ↪ E) (D : Finset E)
    (u : Occ (Site L) p) :
    (ℓ.whole L).eval (fun s => flag (number u s = 1 ∧ e (resident u s) ∈ D)) ≤
      D.card / ℓ.space := by
  rw [Layout.whole_eval,flag_count]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) ℓ.space_pos.le
  refine card_le_card_of_injOn (fun x => e (resident u (wrap L x)))
    (fun _ hx => (mem_filter.mp hx).2.2) ?_
  intro x hx y hy he
  obtain ⟨hx,hs,_⟩ := mem_filter.mp hx
  obtain ⟨hy,ht,_⟩ := mem_filter.mp hy
  apply hz.inj hx hy
  exact (place_resident hs).symm.trans
    ((congrArg (place u) (e.injective he)).trans (place_resident ht))

theorem Layout.zoned.bands (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (v : ℓ.Offset l k) (t : ℕ) (q : Tip (Site L) p) :
    (unif (ℓ.Index l)).eval (fun i => q.margin t (ℓ.small L l k v i)) ≤
      ℓ.factor l k * (boundaryMass t q.2 / ℓ.space) := by
  refine (Layout.amplify L hl hk v (f := q.band t) (fun _ => flag_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (ℓ.factor_nonneg _ _)
  have he := hz.labels (Function.Embedding.refl _) (univ.filter (Border t q.2)) q.1
  rw [boundaryMass,flag_count]
  simp only [Function.Embedding.refl_apply,mem_filter,mem_univ,true_and] at he
  exact he

def toll (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) (u : Occ (Site L) p)
    (t : ℕ) (c : Toss ι) (s : Site L) :=
  flag (number u s = 1 ∧ F.urgent ℓ A (t*((M+1)*(N+1))) (sectionAt (0,0) (resident u s)) c)

omit [Fintype ι] [NeZero L] in
theorem toll_nonneg (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (u : Occ (Site L) p) (t : ℕ) (c : Toss ι) (s : Site L) :
    0 ≤ F.toll ℓ A u t c s := flag_nonneg _

omit [Fintype ι] in
theorem toll_pay (F : Atlas ι p N M H) (hz : ℓ.zoned L) (A : Point → Prop)
    (u : Occ (Site L) p) (t : ℕ) (c : Toss ι) :
    (ℓ.whole L).eval (F.toll ℓ A u t c) ≤ rush ℓ N M t / ℓ.space :=
  (Weighted.eval_mono _ (fun _ _ => flag_mono (fun h =>
    ⟨h.1,F.on_rows ℓ A t c rfl h.2⟩))).trans
    ((hz.labels (sectionAt (0,0)) _ u).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (rush_le F ℓ A t c)) ℓ.space_pos.le))

omit [Fintype ι] in
theorem toll_small (F : Atlas ι p N M H) (hz : ℓ.zoned L) (A : Point → Prop)
    (u : Occ (Site L) p) (t : ℕ) (c : Toss ι) (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (v : ℓ.Offset l k) :
    (unif (ℓ.Index l)).eval (fun i => (ℓ.small L l k v i).eval (F.toll ℓ A u t c)) ≤
      ℓ.factor l k * (rush ℓ N M t / ℓ.space) :=
  (Layout.amplify L hl hk v (F.toll_nonneg ℓ A u t c)).trans
    (mul_le_mul_of_nonneg_left (F.toll_pay hz A u t c) (ℓ.factor_nonneg _ _))

theorem shadow_mono {α : Type} {J D : Finset α} (h : J ⊆ D) (f : Perm α) (t : ℕ) :
    shadow f t J ⊆ shadow f t D :=
  image_mono _ (product_subset_product Subset.rfl h)

end Atlas
end Mott
