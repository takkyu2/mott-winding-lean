module

public import Winding.ShellRank

/-! # Density of roots near any large compact failure in a chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}

theorem large_base (h : Climb ℓ g u z L) : 65536 ≤ ℓ.b := by
  rw [h.radix.binary]
  have := h.radix.size
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ g by omega)

theorem extra_depth (h : Climb ℓ g u z L) (hn : k ≤ ℓ.n) (hk : 8192 ≤ k) :
    7500*k ≤ ℓ.d := by
  have hb := large_base h
  have he := higher_small h
  have hm : 7500*k ≤ 2*ℓ.n*(2*ℓ.n)+2*ℓ.n := by
    exact (Nat.mul_le_mul (by omega : 7500 ≤ 2*ℓ.n) (by omega : k ≤ 2*ℓ.n)).trans
      (Nat.le_add_right _ _)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < ℓ.b)).mp
    ((Nat.pow_le_pow_right ℓ.base_pos hm).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 65536)).trans he))

theorem last_density (h : Climb ℓ g u z L) (ha : 16 ≤ a) (ha' : a ≤ 500)
    (hk : 8192 ≤ k) (hn : k ≤ ℓ.n) (ht : ∀ V, ¬witness ℓ.b d D A ℓ.n V)
    (hi : I ⊆ ℓ.blocks) (hl : ∀ x ∈ I, lastMark ℓ.b a d D A ℓ.n k x) :
    I.card * ℓ.b^k ≤ ℓ.blocks.card := by
  have hb := large_base h
  have hp := ℓ.base_pos
  let m := 15*a*k
  have hm : m ≤ ℓ.d := (Nat.mul_le_mul_right k (by omega : 15*a ≤ 7500)).trans
    (extra_depth h hn hk)
  have he (y) (_ : y ∈ tiles (ℓ.b^(ℓ.d-m)) ℓ.o) :
      (I.filter (fun x => parent (ℓ.b^m) x = y)).card ≤ ℓ.b^((3*a+4)*k) := by
    refine local_count (p := corner (ℓ.b^m) y) hb ha ha' hk hn ht ?_
      (fun _ hx => hl _ (mem_filter.mp hx).1)
    intro x hx
    exact mem_ball.mpr (same_tile_near (pow_pos hp m)
      ((parent_corner (pow_pos hp m) y).trans (mem_filter.mp hx).2.symm))
  have hc := count_by (fun x hx => tiles_up hp hm (hi (show x ∈ I from hx))) he
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [Layout.blocks,tiles_card,tiles_card,← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right hp
  have hm' : (3*a+4)*k + k ≤ m*3 := by
    unfold m
    rw [Nat.mul_right_comm (15*a) k 3]
    conv_lhs => rhs; rw [← one_mul k]
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

def exposed (ℓ : Layout H) (a d : ℕ) (D : Finset Point) (A : Point → Prop) (k : ℕ) :=
  ℓ.blocks.filter (fun x => ¬beyond ℓ.b a d D A ℓ.n k x)

theorem exposed_step (ℓ : Layout H) (a d : ℕ) (D : Finset Point) (A : Point → Prop) (k : ℕ) :
    exposed ℓ a d D A k ⊆ exposed ℓ a d D A (k+1) ∪
      ℓ.blocks.filter (lastMark ℓ.b a d D A ℓ.n (k+1)) := by
  intro x hx
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx
  by_cases h₂ : beyond ℓ.b a d D A ℓ.n (k+1) x
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,by
      refine ⟨by_contra fun hn => h₁ (fun j hj hj' => ?_),h₂⟩
      rcases eq_or_lt_of_le (show k+1 ≤ j from hj) with he|he
      · exact he ▸ hn
      exact h₂ _ he hj'⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hx,h₂⟩)

theorem exposure_density (h : Climb ℓ g u z L) (ha : 16 ≤ a) (ha' : a ≤ 500)
    (hk : 8192 ≤ k) (ht : ∀ V, ¬witness ℓ.b d D A ℓ.n V) :
    (exposed ℓ a d D A k).card * ℓ.b^k ≤ ℓ.blocks.card := by
  have hb := large_base h
  have top (i : ℕ) (hi : ℓ.n ≤ i) : exposed ℓ a d D A i = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact (mem_filter.mp hx).2 (fun j hj hj' => by omega)
  rcases le_total ℓ.n k with he|he
  · simp [top _ he]
  induction he using Nat.decreasingInduction with
  | self => simp [top _ le_rfl]
  | of_succ j hj ih =>
    have hh := ih (by omega)
    have hl := last_density h ha ha' (by omega : 8192 ≤ j+1) hj ht
      (filter_subset (lastMark ℓ.b a d D A ℓ.n (j+1)) ℓ.blocks) (fun _ hx => (mem_filter.mp hx).2)
    have hm := Nat.mul_le_mul_right (ℓ.b^(j+1))
      ((card_le_card (exposed_step ℓ a d D A j)).trans (card_union_le _ _))
    rw [Nat.add_mul] at hm
    have hc := hm.trans (Nat.add_le_add hh hl)
    have he := Nat.mul_le_mul_left ((exposed ℓ a d D A j).card * ℓ.b^j)
      (by omega : 2 ≤ ℓ.b)
    rw [mul_assoc _ _ ℓ.b,← pow_succ] at he
    omega

end Mott.Wind.Shell
