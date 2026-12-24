module

public import Mott.Interior

/-! # Shortest paths with selected coordinates fixed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable [NeZero L] {x y z : Site L} {i : Axis} {f : Site L → ℝ} {c : ℝ}


omit [NeZero L] in
@[simp] theorem ring_zero (x : Fin L) : ringSep x x = 0 := by simp [ringSep]

omit [NeZero L] in
theorem ring_ne {a b : Fin L} (h : a ≠ b) : ringSep a b ≠ 0 := by
  have he : a.val ≠ b.val := fun e => h (Fin.ext e)
  unfold ringSep Nat.dist; omega

omit [NeZero L] in
theorem sep_zero_iff : separation x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_,by rintro rfl; simp⟩
  funext i
  exact Classical.byContradiction fun hn => ring_ne hn (Nat.eq_zero_of_le_zero ((Chime.ring_le x y i).trans_eq h))

omit [NeZero L] in
theorem sep_change (x y z : Site L) (i : Axis) (he : ∀ j, j ≠ i → z j = x j) :
    separation z y + ringSep (x i) (y i) = separation x y + ringSep (z i) (y i) := by
  let f := fun j => ringSep (z j) (y j)
  let g := fun j => ringSep (x j) (y j)
  have hh : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, g j := by
    refine sum_congr rfl fun j hj => ?_
    simp only [f,g,he j (mem_erase.mp hj).1]
  change (∑ j, f j) + g i = (∑ j, g j) + f i
  rw [← add_sum_erase _ f (mem_univ i),← add_sum_erase _ g (mem_univ i),hh]; omega

theorem step_toward (h : x ≠ y) :
    ∃ e : Edge L, src e = x ∧ separation (dst e) y + 1 ≤ separation x y ∧
      ∀ j, x j = y j → dst e j = x j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hh := ring_ne hi
  rw [Circle.dist_difference] at hh
  rcases Circle.nearer _ hh with hf|hb
  · refine ⟨(x,i,true),rfl,?_,?_⟩
    · change separation (ahead x i) y + 1 ≤ _
      have he := sep_change x y (ahead x i) i (fun j hj => by simp [ahead,hj])
      rw [Circle.dist_difference,Circle.dist_difference (ahead x i i)] at he
      simp only [ahead,Function.update_self,finRotate_apply,
        show x i + 1 - y i = x i - y i + 1 by abel] at he
      simp only [ahead,finRotate_apply]; omega
    intro j hj
    have hji : j ≠ i := by rintro rfl; contradiction
    simp [dst,ahead,hji]
  refine ⟨(behind x i,i,false),ahead_behind x i,?_,?_⟩
  · change separation (behind x i) y + 1 ≤ _
    have he := sep_change x y (behind x i) i (fun j hj => by simp [behind,hj])
    rw [Circle.dist_difference,Circle.dist_difference (behind x i i)] at he
    simp only [behind,Function.update_self,finRotate_symm_apply,
      show x i - 1 - y i = x i - y i - 1 by abel] at he
    simp only [behind,finRotate_symm_apply]; omega
  intro j hj
  have hji : j ≠ i := by rintro rfl; contradiction
  simp [dst,behind,hji]

theorem line_bound (hc : 0 ≤ c) (hxy : x i = y i)
    (hedge : ∀ e : Edge L, src e i = y i → dst e i = y i →
      separation (src e) y ≤ separation x y → separation (dst e) y ≤ separation x y →
      |f (src e) - f (dst e)| ≤ c) :
    |f x - f y| ≤ separation x y * c := by
  induction x using WellFounded.induction (measure (fun x => separation x y)).wf with
  | h x ih =>
    by_cases h : x = y
    · subst x; simp
    obtain ⟨e,he,hd,hg⟩ := step_toward h
    have hi := (hg i hxy).trans hxy
    have hh := ih (dst e) (show separation (dst e) y < separation x y by omega) hi
      (fun e' h₁ h₂ h₃ h₄ => hedge e' h₁ h₂ (by omega) (by omega))
    have hv := hedge e (by rw [he,hxy]) hi (by rw [he]) (by omega)
    rw [he] at hv
    refine (abs_sub_le (f x) (f (dst e)) (f y)).trans ?_
    have hu : (separation (dst e) y:ℝ)+1 ≤ separation x y := by exact_mod_cast hd
    linarith only [hv,hh,mul_le_mul_of_nonneg_right hu hc]

end Mott
