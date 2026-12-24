module

public import Mott.ProbeMean
public import Mott.SparseRisk

/-! # Local witnesses to a large number of dark slots -/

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


def clumps (H B K : ℕ) (X : Point) : Finset (Finset Point) :=
  (tiles H X).biUnion fun x => ((tiles H X) ∩ ball (16*B) x).powersetCard K

theorem clump_card (H B K : ℕ) (X : Point) :
    (clumps H B K X).card ≤ H^3 * ((32*B+1)^3)^K := by
  rw [← tiles_card H X]
  apply card_biUnion_le_card_mul
  intro x _
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left
    ((card_le_card inter_subset_right).trans (by
      rw [show 32*B = 2*(16*B) by omega]; exact ball_card _ _)) _)

theorem clump_spec (hv : V ∈ clumps H B K X) : V ⊆ tiles H X ∧ V.card = K := by
  obtain ⟨_,_,hv⟩ := mem_biUnion.mp hv
  obtain ⟨h,h'⟩ := mem_powersetCard.mp hv
  exact ⟨h.trans inter_subset_left,h'⟩

theorem not_quiet (hh : 0 < H) (h : ¬ F.quiet P c i B K X) :
    ∃ V ∈ clumps H B K X, ∀ x ∈ V, F.dark P c i x := by
  unfold quiet at h
  obtain ⟨x,hx⟩ := not_forall.mp h
  let W := (ball (8*B) x).filter fun y => F.dark P c i y ∧ parent H y = X
  have hw : K < W.card := lt_of_not_ge hx
  obtain ⟨u,hu⟩ := card_pos.mp ((Nat.zero_le K).trans_lt hw)
  obtain ⟨V,hv,hc⟩ := exists_subset_card_eq hw.le
  refine ⟨V,mem_biUnion.mpr ⟨u,(mem_tiles hh).mpr (mem_filter.mp hu).2.2,
    mem_powersetCard.mpr ⟨?_,hc⟩⟩,fun _ hy => (mem_filter.mp (hv hy)).2.1⟩
  intro y hy
  obtain ⟨hy,_,he⟩ := mem_filter.mp (hv hy)
  exact mem_inter.mpr ⟨(mem_tiles hh).mpr he,
    mem_ball.mpr (((mem_ball.mp (mem_filter.mp hu).1).symm.trans (mem_ball.mp hy)).mono
      (by omega))⟩

def menu (M H B K : ℕ) (X : Point) :=
  (univ : Finset (Fin (M+1))) ×ˢ clumps H B K X

def options (M H B K : ℕ) := (M+1)*(H^3 * ((32*B+1)^3)^K)

abbrev Entries (M H B K : ℕ) (V : Finset Point) :=
  ∀ X : ↥V, ↥(menu M H B K X.val)

theorem entries_size (M H B K : ℕ) (V : Finset Point) :
    Fintype.card (Entries M H B K V) ≤ (options M H B K)^V.card := by
  rw [Fintype.card_pi]
  refine le_trans (prod_le_pow_card univ _ (options M H B K) ?_) (by simp)
  intro X _
  rw [Fintype.card_coe,menu,card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (clump_card _ _ _ _)

end Atlas
end Mott
