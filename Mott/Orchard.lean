module

public import Mott.Season

/-! # Fixed absorbers and the common surviving tree -/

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

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

variable {ε q δ : ℝ}

variable {V : Finset Point}


def Layout.useful (ℓ : Layout H) (A : Point → Prop) := ℓ.trace (ready ℓ.b A)

structure Seed (ℓ : Layout H) (A : Point → Prop) (U : Finset Point) : Prop where
  spread : Spread ℓ.b ℓ.n 1 U
  size : U.card = ℓ.capacity
  good : ∀ X ∈ U, ℓ.useful A X

def Layout.jointTree (ℓ : Layout H) (A A' : Point → Prop) :=
  spine ℓ.b ℓ.d ℓ.o (meet (ready ℓ.b A) (ready ℓ.b A'))

variable {A' : Point → Prop}

theorem Layout.layer (ℓ : Layout H) (A A' : Point → Prop) :
    Layered ℓ.b ℓ.d (ℓ.jointTree A A') :=
  (two_holes _ _ _ _).spine ℓ.base_pos _

theorem useful_iff : ℓ.jointTree A A' 0 X ↔ ℓ.useful A X ∧ ℓ.useful A' X := by
  rw [Layout.jointTree,spine_zero]
  exact ⟨fun h => ⟨⟨h.1,fun j hj => (h.2 j hj).1⟩,⟨h.1,fun j hj => (h.2 j hj).2⟩⟩,
    fun h => Inside.and h.1 h.2⟩

theorem joint_trace (h : ℓ.useful A X) (h' : ℓ.useful A' X) :
    ℓ.trace (ℓ.jointTree A A') X :=
  (Inside.and h h').spine ℓ.base_pos

theorem accepted (h : ℓ.useful A X) : A X := ready_zero.mp (Inside.bottom h)

def forest (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) :=
  ℓ.jointTree A (F.fitTest ℓ (ℓ.useful A) P c)

theorem forest_fit (h : F.forest ℓ A P c 0 X) (i : Fin (M+1)) :
    F.FitRow ℓ.B ℓ.K ℓ.a P c i X := by
  obtain ⟨h₁,h₂⟩ := useful_iff.mp h
  exact accepted h₂ h₁ i

theorem pin_mono (hv : V ⊆ U) : F.pins V ⊆ F.pins U :=
  image_mono _ (product_subset_product (subset_refl _) (biUnion_subset_biUnion_of_subset_left (tiles H) hv))

def keep (ℓ : Layout H) (U : Finset Point) (A' : Point → Prop) :=
  U.filter (ℓ.useful A')

def shortage (ℓ : Layout H) (U : Finset Point) (A' : Point → Prop) :=
  2*(keep ℓ U A').card < ℓ.capacity

theorem Seed.ground (h : Seed ℓ A U) (ht : F.Trial ℓ (ℓ.useful A) T)
    (hs : ∀ X, ℓ.useful A X → F.Sound ℓ.B X) (hr : RangeOK ℓ C S M)
    (hh : 8 ≤ ℓ.σ^2) (hp : OnCuts P)
    (hu : F.pins U ⊆ P) (hd : Disjoint T (F.pins U))
    (hn : ¬shortage ℓ U (F.fitTest ℓ (ℓ.useful A) P c)) :
    F.Ground ℓ (F.search ℓ.B C S T) P c (F.forest ℓ A P c) := by
  let V := keep ℓ U (F.fitTest ℓ (ℓ.useful A) P c)
  have hv : V ⊆ U := filter_subset _ _
  have hv' := pin_mono (F := F) hv
  refine ⟨ht.inspect hs hr,hr.initial,hp,ℓ.layer _ _,fun i _ h' => forest_fit h' i,
    V,?_,?_,le_of_not_gt hn,hv'.trans hu,Disjoint.mono_right hv' hd⟩
  · simpa only [Layout.light,Nat.cast_one] using (h.spread.mono hv).sparse
      (d := ℓ.d) hh
  intro X hx
  exact joint_trace (h.good X (hv hx)) (mem_filter.mp hx).2

end Atlas
end Mott
