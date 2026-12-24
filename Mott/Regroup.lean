module

public import Mott.Clump

/-! # Combining local choices into a single admissible trial -/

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


theorem imposed {g : E → Point} {W : Finset E} (h : Spread b n 1 V)
    (hs : ∀ z ∈ W, g z ∈ V)
    (hc : ∀ X ∈ V, (W.filter fun z => g z = X).card ≤ K)
    {s : ℝ} (hh : 8 ≤ s^2) :
    Sparse b d s K W g := by
  intro j hj X
  have hm : ∀ z ∈ W.filter (fun z => parent (b^j) (g z) = X), g z ∈ fiberAt (b^j) V X :=
    fun z hz => mem_filter.mpr ⟨hs z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  have ht := count_by hm (k := K) (fun x hx =>
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (hc _ (mem_filter.mp hx).1))
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht)
    (by positivity : 0 ≤ (4:ℝ)^j)) ?_
  rw [Nat.cast_mul,mul_comm _ (K:ℝ),mul_left_comm]
  have hu := h.sparse hh j hj X
  rw [Nat.cast_one,one_mul] at hu
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

theorem regroup (h : Spread ℓ.b ℓ.n 1 V) (hh : 8 ≤ ℓ.σ^2)
    (hs : ∀ z ∈ T, F.box z ∈ V) (hc : ∀ X ∈ V, (T.filter fun z => F.box z = X).card ≤ ℓ.K)
    (hl : ∀ z ∈ T, F.Listed z) (ha : ∀ X ∈ V, A X)
    (ht : ∀ z ∈ T, ∀ v ∈ T, Near 1 (F.box z) (F.box v) → v.1.1 = z.1.1) :
    F.Trial ℓ A T := by
  refine ⟨hl,fun z hz => ha _ (hs z hz),ht,(count_by hs hc).trans ?_,imposed h hs hc hh⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by simpa [Layout.capacity] using h.size)

def select (F : Atlas ι p N M H) (g : Entries M H B K V) (u : ↥V) :=
  (g u).val.2.image (F.mark (g u).val.1)

def subjects (F : Atlas ι p N M H) (g : Entries M H B K V) := univ.biUnion (F.select g)

variable {g : Entries M H B K V}

theorem selection (u : ↥V) (h : F.Sound B u.val) (hz : z ∈ F.select g u) :
    F.Listed z ∧ F.box z = u.val ∧ z.1.1 = (g u).val.1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hv := clump_spec (mem_product.mp (g u).property).2
  obtain ⟨_,h₁,h₂⟩ := h.label (hv.1 hx) (g u).val.1
  exact ⟨h₁,h₂,rfl⟩

theorem select_card (g : Entries M H B K V) (u : ↥V) (h : F.Sound B u.val) :
    (F.select g u).card = K := by
  have hv := clump_spec (mem_product.mp (g u).property).2
  refine (card_image_of_injOn ?_).trans hv.2
  intro x hx y hy he
  exact (h.read_at (hv.1 hx)).symm.trans
    ((congrArg F.loc he).trans (h.read_at (hv.1 hy)))

theorem subjects_card (g : Entries M H B K V) (h : ∀ X ∈ V, F.Sound B X) :
    (F.subjects g).card = V.card*K := by
  have hd : (↑(univ : Finset (↥V)) : Set (↥V)).PairwiseDisjoint (F.select g) := by
    intro u _ v _ hn
    exact disjoint_left.mpr fun _ hu hv => hn (Subtype.ext
      ((selection u (h _ u.property) hu).2.1.symm.trans (selection v (h _ v.property) hv).2.1))
  rw [subjects,card_biUnion hd]
  simp only [fun u => select_card g u (h _ u.property),sum_const,smul_eq_mul,
    card_univ,Fintype.card_coe]

theorem subjects_trial (g : Entries M H ℓ.B ℓ.K V) (h : Spread ℓ.b ℓ.n 1 V)
    (hh : 8 ≤ ℓ.σ^2) (hf : Separated V) (ha : ∀ X ∈ V, A X)
    (hs : ∀ X ∈ V, F.Sound ℓ.B X) : F.Trial ℓ A (F.subjects g) := by
  have he (z) (hz : z ∈ F.subjects g) :
      ∃ u : ↥V, z ∈ F.select g u ∧ F.Listed z ∧ F.box z = u.val ∧ z.1.1 = (g u).val.1 := by
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hz
    exact ⟨u,hu,selection u (hs _ u.property) hu⟩
  apply regroup h hh _ _ _ ha
  · intro z hz v hv hn
    obtain ⟨u,_,_,h₁,h₂⟩ := he z hz
    obtain ⟨u',_,_,h₃,h₄⟩ := he v hv
    rw [h₁,h₃] at hn
    have hh' : u = u' := Subtype.ext (by_contra fun h' =>
      hf _ u.property _ u'.property h' (hn.mono (by decide)))
    rw [h₂,h₄,hh']
  · intro z hz
    obtain ⟨u,_,_,h',_⟩ := he z hz
    exact h'.symm ▸ u.property
  · intro X hX
    apply le_trans (card_le_card _) (select_card g ⟨X,hX⟩ (hs _ hX)).le
    intro z hz
    obtain ⟨u,hu,_,he',_⟩ := he z (mem_filter.mp hz).1
    have hh' : (⟨X,hX⟩ : ↥V) = u := Subtype.ext ((mem_filter.mp hz).2.symm.trans he')
    rwa [hh']
  intro z hz
  obtain ⟨_,_,hl,_⟩ := he z hz
  exact hl

end Atlas
end Mott
