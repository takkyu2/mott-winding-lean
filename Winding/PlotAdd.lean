module

public import Winding.PlotSpace

/-! # Extending a sparse set by witnesses from one distant centre -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V W : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}

theorem spread_add (hu : Spread b n 1 U) (hv : Spread b n 1 V)
    (hs : ∀ x ∈ U, ∀ y ∈ V, parent (b^n) x ≠ parent (b^n) y)
    (he : (U ∪ V).card ≤ 1*2^n) : Spread b n 1 (U ∪ V) := by
  refine ⟨he,?_⟩
  intro j X
  by_cases hj : n < j
  · exact (card_filter_le _ _).trans (he.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) hj.le)))
  have hd (x) (hx : x ∈ U) (y) (hy : y ∈ V) (ht : parent (b^j) x = X)
      (ht' : parent (b^j) y = X) : False := by
    apply hs _ hx _ hy
    rw [← parent_extend (le_of_not_gt hj),← parent_extend (le_of_not_gt hj) y,ht,ht']
  rw [fiberAt,filter_union]
  rcases eq_empty_or_nonempty (fiberAt (b^j) U X) with h|h
  · rw [show U.filter (fun x => parent (b^j) x = X) = ∅ from h,empty_union]
    exact hv.count j X
  obtain ⟨x,hx⟩ := h
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  have hh : V.filter (fun y => parent (b^j) y = X) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun y hy => hd x hx y (mem_filter.mp hy).1 ht
      (mem_filter.mp hy).2)
  rw [hh,union_empty]
  exact hu.count j X


theorem separate (hb : 2 ≤ b) (hk : k ≤ n) (hx : X ∉ exclude b n U)
    (hw : W ∈ arena b k X) (hv : V ∈ lots W) :
    ∀ x ∈ U, ∀ y ∈ V, parent (b^n) x ≠ parent (b^n) y := by
  intro x hu y hy
  have hn := arena_range hb hw (mem_powerset.mp (mem_filter.mp hv).1 hy)
  apply scale_separate (by omega : 0 < b) le_rfl (Near.refl (2*reach b n) x)
    (hn.mono (Nat.mul_le_mul_left _ (reach_mono hb hk)))
  exact fun h => hx (mem_biUnion.mpr ⟨x,hu,mem_ball.mpr h⟩)

theorem add_witness (hb : 2 ≤ b) (hk : k ≤ n) (hu : Spread b n 1 U)
    (he : U.card + 2^k + t ≤ 2^n) (hx : X ∉ exclude b n U)
    (hw : W ∈ arena b k X) (hv : V ∈ lots W) :
    Spread b n 1 (U ∪ V) ∧ (U ∪ V).card + t ≤ 2^n ∧
      (U ∪ V).card = U.card + V.card := by
  have hs := separate hb hk hx hw hv
  have h₀ : Disjoint U V := disjoint_left.mpr (fun x hx hx' => hs x hx x hx' rfl)
  have h₁ : V.card ≤ 2^k :=
    (card_le_card (mem_powerset.mp (mem_filter.mp hv).1)).trans_eq (arena_spec hw).1
  have h₂ := (arena_spec hw).2.mono (mem_powerset.mp (mem_filter.mp hv).1)
  have h₃ : Spread b n 1 V := ⟨by omega,h₂.count⟩
  have h₄ := card_union_of_disjoint h₀
  exact ⟨spread_add hu h₃ hs (by omega),by omega,h₄⟩

end Mott.Wind.Plots
