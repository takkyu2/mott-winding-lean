module

public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset

/-! # Components in a finite graph, with a boundary included in the exclusion set -/

@[expose] public section
noncomputable section
open Classical Finset

namespace Mott

/-- Closed neighborhoods. The vertex set need not be ordered. -/
structure Vicinity (V : Type) where
  hood : V → Finset V
  self : ∀ x, x ∈ hood x
  flip : ∀ {x y}, y ∈ hood x → x ∈ hood y

namespace Vicinity
variable {V : Type} [DecidableEq V] (G : Vicinity V) {A B D R : Finset V} {x y : V}

def near (A : Finset V) : Finset V := A.biUnion G.hood

@[simp] theorem mem_near : y ∈ G.near A ↔ ∃ x ∈ A, y ∈ G.hood x := mem_biUnion

theorem subset_near (A : Finset V) : A ⊆ G.near A := fun x hx =>
  G.mem_near.mpr ⟨x, hx, G.self x⟩

theorem near_mono (h : A ⊆ B) : G.near A ⊆ G.near B := by
  intro x hx
  obtain ⟨y, hy, he⟩ := G.mem_near.mp hx
  exact G.mem_near.mpr ⟨y,h hy,he⟩

theorem near_card {d : ℕ} (hd : ∀ x, (G.hood x).card ≤ d) (A : Finset V) :
    (G.near A).card ≤ A.card * d := by
  exact card_biUnion_le_card_mul A G.hood d (fun x _ => hd x)

def Sealed (D A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ D, y ∈ G.hood x → y ∈ A

/-- Every part of A is reached from some seed in R. -/
def Rooted (A R : Finset V) : Prop :=
  ∀ B : Finset V, G.Sealed A B → (∀ y ∈ A, y ∈ R → y ∈ B) → A ⊆ B

def Connected (A : Finset V) : Prop := A.Nonempty ∧ ∀ x ∈ A, G.Rooted A {x}

def component (D : Finset V) (x : V) : Finset V :=
  D.filter fun y => ∀ B : Finset V, G.Sealed D B → x ∈ B → y ∈ B

omit [DecidableEq V] in
theorem comp_subset (D : Finset V) (x : V) : G.component D x ⊆ D :=
  filter_subset _ _

omit [DecidableEq V] in
theorem comp_self (hx : x ∈ D) : x ∈ G.component D x := mem_filter.mpr ⟨hx,fun _ _ h => h⟩

omit [DecidableEq V] in
theorem comp_min (h : G.Sealed D A) (hx : x ∈ A) : G.component D x ⊆ A :=
  fun _ hy => (mem_filter.mp hy).2 _ h hx

omit [DecidableEq V] in
theorem comp_sealed (D : Finset V) (x : V) : G.Sealed D (G.component D x) := by
  intro y hy z hz e
  refine mem_filter.mpr ⟨hz, fun B hB hx => ?_⟩
  exact hB y (G.comp_min hB hx hy) z hz e

theorem sealed_sdiff (h : G.Sealed D A) : G.Sealed D (D \ A) := by
  intro x hx y hy e
  exact mem_sdiff.mpr ⟨hy, fun he => (mem_sdiff.mp hx).2
    (h y he x (mem_sdiff.mp hx).1 (G.flip e))⟩

omit [DecidableEq V] in
theorem sealed_trans (h : G.Sealed D A) (h' : G.Sealed A B) (hs : B ⊆ A) :
    G.Sealed D B := fun x hx y hy e => h' x hx y (h x (hs hx) y hy e) e

theorem comp_symmetric (hx : x ∈ D) (hy : y ∈ G.component D x) : x ∈ G.component D y := by
  by_contra he
  have hv := G.comp_min (G.sealed_sdiff (G.comp_sealed D y)) (mem_sdiff.mpr ⟨hx,he⟩) hy
  exact (mem_sdiff.mp hv).2 (G.comp_self (G.comp_subset _ _ hy))

theorem comp_eq (hx : x ∈ D) (hy : y ∈ G.component D x) :
    G.component D y = G.component D x :=
  Subset.antisymm (G.comp_min (G.comp_sealed _ _) hy)
    (G.comp_min (G.comp_sealed _ _) (G.comp_symmetric hx hy))

theorem comp_connected (hx : x ∈ D) : G.Connected (G.component D x) := by
  refine ⟨⟨x,G.comp_self hx⟩, ?_⟩
  intro y hy B hb hr
  have hyb := hr y hy (mem_singleton_self _)
  let C := G.component D x
  have he : G.Sealed D (B ∩ C) := by
    intro i hi j hj e
    have hc := G.comp_sealed D x i (mem_inter.mp hi).2 j hj e
    exact mem_inter.mpr ⟨hb i (mem_inter.mp hi).1 j hc e, hc⟩
  have hs := G.comp_min he (mem_inter.mpr ⟨hyb,hy⟩)
  rw [G.comp_eq hx hy] at hs
  exact hs.trans inter_subset_left

omit [DecidableEq V] in
theorem comp_unique (hs : A ⊆ D) (hc : G.Connected A) (he : G.Sealed D A) (hx : x ∈ A) :
    G.component D x = A := by
  refine Subset.antisymm (G.comp_min he hx) (hc.2 x hx _ ?_ ?_)
  · exact fun i hi j hj e => G.comp_sealed D x i hi j (hs hj) e
  · intro y _ hy
    rw [mem_singleton.mp hy]
    exact G.comp_self (hs hx)

theorem comp_rest (D : Finset V) (x : V) :
    D \ G.component D x ⊆ D \ G.near (G.component D x) := by
  intro y hy
  obtain ⟨hd,hc⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨hd,fun hn => ?_⟩
  obtain ⟨z,hz,e⟩ := G.mem_near.mp hn
  exact hc (G.comp_sealed D x z hz y hd e)

theorem rooted_erase (h : G.Rooted D R) (hx : x ∉ D) : G.Rooted D (R.erase x) :=
  fun B he hr => h B he fun y hy hyR => hr y hy (mem_erase.mpr
    ⟨fun e => hx (e ▸ hy), hyR⟩)

theorem rooted_next (h : G.Rooted D R) (x : V) :
    G.Rooted (D.erase x) (R.erase x ∪ G.hood x) := by
  intro B he hr y hy
  have hs : G.Sealed D (insert x B) := by
    intro a ha b hb e
    by_cases hbx : b = x
    · exact mem_insert.mpr (.inl hbx)
    have hb' := mem_erase.mpr ⟨hbx,hb⟩
    refine mem_insert.mpr (.inr ?_)
    rcases mem_insert.mp ha with rfl|ha
    · exact hr b hb' (mem_union_right _ e)
    · exact he a ha b hb' e
  have hv : D ⊆ insert x B := h _ hs fun z hz hzR => by
    by_cases hzx : z = x
    · exact mem_insert.mpr (.inl hzx)
    exact mem_insert.mpr (.inr (hr z (mem_erase.mpr ⟨hzx,hz⟩)
      (mem_union_left _ (mem_erase.mpr ⟨hzx,hzR⟩))))
  exact (mem_insert.mp (hv (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1

end Vicinity
end Mott
