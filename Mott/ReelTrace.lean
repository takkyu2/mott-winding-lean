module

public import Mott.Reel
public import Mott.Factor

/-! # Projecting the labelled, closed measure onto films with conditional permutations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}


def slotTest (J : LabelKernel S p) (F : (S → ℕ) → Wiring p → ℝ) :=
  ∑ u : Occ S p, ∑ π, wire J u u π * F u.val π

def canonW (p : ℕ) (B : Matrix S S ℝ) (h t : ℝ) (z : Film S K n m) :=
  if ∑ x, initial z x = p then closedW B h t z else 0

omit [DecidableEq S] [Fintype A] in
theorem part_diag (R : Record S A) (p : ℕ) (z : A) (F : (S → ℕ) → ℝ) :
    ∑ u : Occ S p, R.part u u z * F u.val =
      (if ∑ x, R.first z x = p then R.wt z * glue (R.last z) (R.first z) else 0) *
      F (R.first z) := by
  by_cases he : ∑ x, R.first z x = p
  · let u : Occ S p := ⟨R.first z,he⟩
    rw [sum_eq_single u,ite_eq_left he]
    · change (if R.first z = R.first z ∧ R.last z = R.first z then R.wt z else 0) *
        F (R.first z) = _
      simp [glue]
    · intro v _ hv
      have hn : R.first z ≠ v.val := fun h => hv (Subtype.ext h.symm)
      simp [Record.part,hn]
    · simp
  rw [ite_eq_right he,zero_mul]
  refine sum_eq_zero fun u _ => ?_
  have hn : R.first z ≠ u.val := fun h => he (by rw [h]; exact u.2)
  simp [Record.part,hn]

theorem reel_trace (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h w : ℝ)
    (F : (S → ℕ) → Wiring p → ℝ) :
    slotTest (mesh p (m+1) (n+1) h w B) F =
      ∑ z : Film S K n m, canonW p B h (w / ((n+1:ℕ):ℝ)) z *
        (spool hp z).eval (fun π => F (initial z) (turn π)) := by
  unfold slotTest
  simp_rw [reel_test hp n m]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => part_diag _ _ z (fun v => (spool hp z).eval (fun π =>
    F v (turn π)))

theorem reel_pair (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h w : ℝ) :
    pairTrace (mesh p (m+1) (n+1) h w B) =
      ∑ z : Film S K n m, canonW p B h (w / ((n+1:ℕ):ℝ)) z *
        (spool hp z).eval (fun π => pair (turn π)) := by
  rw [pairTrace_slot (mesh_anonymous _ _ _ _ _ _)]
  exact reel_trace hp n m B h w (fun _ => pair)

theorem canonW_total (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h w : ℝ) :
    ∑ z : Film S K n m, canonW p B h (w / ((n+1:ℕ):ℝ)) z =
      symTrace (mesh p (m+1) (n+1) h w B) := filmSum_glue hp n m B h w

variable {B : Matrix S S ℝ} {h t w : ℝ} {z : Film S K n m}

theorem canon_nonneg (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (p : ℕ) (z : Film S K n m) :
    0 ≤ canonW p B h t z := by
  rw [canonW]; split
  · exact closedW_nonneg hb ht _
  exact le_rfl

theorem canon_of_ne (hz : canonW p B h t z ≠ 0) :
    (∑ x, initial z x = p) ∧ Closed z := by
  rw [canonW] at hz
  split at hz
  · exact ⟨by assumption,closed_of_ne hz⟩
  contradiction

def fixedLaw (K n m p : ℕ) (h : ℝ) (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) :
    Weighted (Film S K n m) where
  dom := univ.filter fun z => canonW p B h t z ≠ 0
  w := canonW p B h t
  nonneg z _ := canon_nonneg hb ht p z

theorem fixed_eval (p : ℕ) (h : ℝ) (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (F : Film S K n m → ℝ) :
    (fixedLaw K n m p h hb ht).eval F = ∑ z, canonW p B h t z * F z := by
  rw [Weighted.eval]
  refine sum_subset (subset_univ _) ?_
  intro z hz hn
  have he : canonW p B h t z = 0 := by
    by_contra hx; exact hn (mem_filter.mpr ⟨hz,hx⟩)
  change canonW p B h t z * F z = 0
  rw [he,zero_mul]

theorem fixed_total (hp : p ≤ K) (n m : ℕ) (h w : ℝ) (hb : ∀ x y, 0 ≤ B x y)
    (ht : 0 ≤ w / ((n+1:ℕ):ℝ)) :
    (fixedLaw K n m p h hb ht).total = symTrace (mesh p (m+1) (n+1) h w B) := by
  have he := fixed_eval (K := K) (n := n) (m := m) p h hb ht (fun _ => 1)
  simpa only [Weighted.eval_const,mul_one,one_mul,canonW_total hp n m B h w] using he

end Mott
