module

public import Mott.Twigs

/-! # Enumerating children in binary subtrees -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {r j' t : ℕ} {X Y : Point} {V U W : Finset Point}


abbrev Fork (b : ℕ) (U : Finset Point) := ↥U → Site b × Site b

def pairOf (g : Fork b U) (u : ↥U) : Finset Point :=
  {child b u.val (g u).1, child b u.val (g u).2}

def branch (g : Fork b U) := univ.biUnion (pairOf g)

def proper (g : Fork b U) := ∀ u, (g u).1 ≠ (g u).2

theorem fork_count (b : ℕ) (U : Finset Point) :
    Fintype.card (Fork b U) = (b^6)^U.card := by
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,site_card,← pow_add]

variable {g : Fork b U}

theorem pair_parent {z : Point} {u : ↥U} (h : z ∈ pairOf g u) :
    parent b z = u.val := by
  simp only [pairOf,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> exact parent_child _ _

theorem branch_parent {z : Point} (h : z ∈ branch g) :
    parent b z ∈ U := by
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
  rw [pair_parent hu]; exact u.property

theorem branch_fiber (g : Fork b U) (x) (hx : x ∈ U) :
    (fiberAt b (branch g) x).card ≤ 2 := by
  have hs : fiberAt b (branch g) x ⊆ pairOf g ⟨x,hx⟩ := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hy
    have he' : (⟨x,hx⟩ : ↥U) = u := Subtype.ext (he.symm.trans (pair_parent hu))
    rwa [he']
  exact (card_le_card hs).trans (card_le_two)

theorem branch_card (h : proper g) : (branch g).card = U.card*2 := by
  have hs : (Set.univ : Set (↥U)).PairwiseDisjoint (pairOf g) := by
    intro u _ v _ huv
    exact disjoint_left.mpr fun _ hu hv =>
      huv (Subtype.ext ((pair_parent hu).symm.trans (pair_parent hv)))
  rw [branch,card_biUnion (by simpa using hs)]
  have he (u) : (pairOf g u).card = 2 := card_pair
    (fun h' => h u (child_inj _ _ h'))
  simp only [he,sum_const,smul_eq_mul,card_univ,Fintype.card_coe]

theorem Spread.branch (h : Spread b n r U) (g : Fork b U) :
    Spread b (n+1) r (BoxGrid.branch g) :=
  h.lower (fun _ => branch_parent) (branch_fiber _)

def double (b : ℕ) (A : Point → Prop) (X : Point) :=
  ∃ u v : Site b, u ≠ v ∧ A (child b X u) ∧ A (child b X v)

theorem all_double {A : Point → Prop} (h : ∀ X ∈ U, double b A X) :
    ∃ g : Fork b U, proper g ∧ ∀ y ∈ branch g, A y := by
  choose u v hu hv hw using fun x : ↥U => h x.val x.property
  let g : Fork b U := fun x => (u x,v x)
  refine ⟨g,hu,?_⟩
  intro y hy
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
  simp only [pairOf,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact hv x
  exact hw x

end BoxGrid
end Mott
