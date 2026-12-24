module

public import Mott.Charge

/-! # Unit slides using *all* short objects of charge -1

The potential insertions can overlap. Only the sum of weights at a vertex,
not the number of mutually conflicting candidates, enters the proof. -/

@[expose] public section
noncomputable section
open Classical Finset

namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w : Ω → ℝ} {D : Finset V} {R A B : Finset Ω}
  {p : Ω} {ρ : ℝ} {Q : Ω → ℤ}

def LocalBudget (w : Ω → ℝ) (D : Finset V) (R : Finset Ω) (ρ : ℝ) :=
  R ⊆ F.objects D ∧ ∀ x, ∑ q ∈ R with x ∈ F.supp q, w q ≤ ρ

theorem insert_cost (hw : ∀ p, 0 ≤ w p) (hc : F.LocalBudget w D R ρ)
    (ha : A ∈ F.bags D) (_hp : p ∈ A) :
    |F.avail w D R (A.erase p) - F.avail w D R A| ≤ ρ * (F.ban p).card := by
  unfold avail
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ R, ∑ x ∈ F.ban p, if x ∈ F.supp q then w q else 0 := by
      refine sum_le_sum fun q _ => ?_
      by_cases he : Disjoint (F.ban p) (F.supp q)
      · have hi : A.erase p ∈ F.bags (D \ F.ban q) ↔ A ∈ F.bags (D \ F.ban q) := by
          refine ⟨fun h => F.bags_sdiff.mpr ⟨ha,fun a h' => ?_⟩,
            fun h => F.bags_subset h (erase_subset _ _)⟩
          by_cases h₁ : a = p
          · exact h₁.symm ▸ F.ban_symm he
          exact (F.bags_sdiff.mp h).2 a (mem_erase.mpr ⟨h₁,h'⟩)
        rw [if_congr hi rfl rfl, sub_self, abs_zero]
        exact sum_nonneg fun x _ => by split <;> first | exact hw q | exact le_rfl
      obtain ⟨x,hx,hq⟩ := not_disjoint_iff.mp he
      refine le_trans ?_ (single_le_sum (f := fun y => if y ∈ F.supp q then w q else 0)
        (fun _ _ => by split <;> first | exact hw q | exact le_rfl) hx)
      rw [ite_eq_left hq]
      have := hw q
      split <;> split <;> rw [abs_le] <;> constructor <;> linarith
    _ ≤ _ := by
      rw [sum_comm, mul_comm]
      simpa only [sum_filter, sum_const, nsmul_eq_mul] using
        sum_le_sum (s := F.ban p) (fun x _ => hc.2 x)

theorem all_slides (hw : ∀ p, 0 ≤ w p)
    (hr : R ⊆ F.objects D) (hc : F.LocalBudget w D R ρ)
    (hq : ∀ p ∈ R, Q p = -1) {b : ℝ} (hb : 1 ≤ b)
    (hshort : ∀ p ∈ R, ρ * (F.ban p).card ≤ b) :
    (F.law hw D).Slides (charge Q) (count R) (F.avail w D R) b := by
  refine ⟨fun _ _ => count_nonneg _ _, fun _ _ => F.avail_nonneg hw _ _ _, ?_⟩
  intro f g hfg
  rw [law_eval,law_eval,F.mark_int w hr,F.avail_int]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (F.massOn_le hw (fun A ha => ?_)) (hw p)
  have hi := F.bags_insert (hr hp) ha
  refine hfg _ hi _ (F.bags_mono sdiff_subset ha) ?_
  have he := F.fresh (hr hp) ha
  refine ⟨?_,?_,?_⟩
  · rw [charge,charge,sum_insert he,hq p hp]; omega
  · rw [count,count,sum_insert he,add_sub_cancel_right,mark,flag_one hp,abs_one]
    exact hb
  have hc' := F.insert_cost hw hc hi (mem_insert_self p A)
  rw [erase_insert he, abs_sub_comm] at hc'
  exact hc'.trans (hshort _ hp)

theorem remove_cost (hw : ∀ p, 0 ≤ w p) (hc : F.LocalBudget w D R ρ)
    (ha : A ∈ F.bags D) (hs : B ⊆ A) :
    F.avail w D R (A \ B) ≤ F.avail w D R A + ∑ p ∈ B, ρ * (F.ban p).card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    have hb : p ∈ A := hs (mem_insert_self _ _)
    have hi := F.insert_cost hw hc (F.bags_subset ha (sdiff_subset (s := A) (t := B)))
      (mem_sdiff.mpr ⟨hb,hp⟩)
    have he : A \ insert p B = (A \ B).erase p := by ext; simp; tauto
    rw [he, sum_insert hp]
    linarith only [(abs_le.mp hi).2, ih (subset_insert _ _ |>.trans hs)]

end Mott.Catalogue
