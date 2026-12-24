module

public import Mott.Draw

/-! # A slice is a product of local factors with conservation of slot counts -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K p : ℕ}

def leg (B : Matrix S S ℝ) (t : ℝ) (a b : S) : ℝ :=
  (if a = b then 1 else 0) + t * B a b

def rowWeight (B : Matrix S S ℝ) (h t : ℝ) (a : S) (z : Row S K) : ℝ :=
  Real.exp (-t * atom h z.1.val) * ∏ j, leg B t a (z.2 j)

def drawWeight (B : Matrix S S ℝ) (h t : ℝ) (z : Draw S K) : ℝ :=
  ∏ a, rowWeight B h t a (z a)

theorem drawWeight_eq (B : Matrix S S ℝ) (h t : ℝ) (u : Occ S p) (hp : p ≤ K)
    (y : Config S p) :
    drawWeight B h t (seatDraw u hp y) = slice p h B t (place u) y := by
  rw [slice_apply, occupation_place, diagonalEnergy, mul_sum, Real.exp_sum, parallelStep,
    of_apply]
  simp only [drawWeight, rowWeight, seatDraw, prod_mul_distrib]
  congr 1
  let f := fun i => leg B t (place u i) (y i)
  change _ = ∏ i, f i
  rw [← Equiv.prod_comp (frame u).symm f, Fintype.prod_sigma]
  refine prod_congr rfl fun a _ => prod_congr rfl fun j _ => ?_
  simp only [f, place, apply_symm_apply]

theorem forgetWire_draw (B : Matrix S S ℝ) (h t : ℝ) (u v : Occ S p) (hp : p ≤ K) :
    forgetWire (slice p h B t) u v =
      ∑ z : Draw S K, if input z = u.val ∧ arrive z = v.val then drawWeight B h t z else 0 := by
  rw [forgetWire_apply, labels, sum_filter]
  have hs := sum_inputs u hp (fun z => if arrive z = v.val then drawWeight B h t z else 0)
  simp only [seatDraw_arrive, drawWeight_eq, ← ite_and] at hs
  rw [hs]
  refine sum_congr rfl fun y _ => ?_
  have he : (occupation y).val = v.val ↔ occupation y = v :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp only [he]

omit [Fintype S] in
theorem leg_nonneg {B : Matrix S S ℝ} {t : ℝ} (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (x y : S) : 0 ≤ leg B t x y :=
  add_nonneg (by split <;> simp) (mul_nonneg ht (hb _ _))

omit [Fintype S] in
theorem rowWeight_nonneg {B : Matrix S S ℝ} {h t : ℝ} (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (a : S) (z : Row S K) : 0 ≤ rowWeight B h t a z :=
  mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => leg_nonneg hb ht _ _)

theorem drawWeight_nonneg {B : Matrix S S ℝ} {h t : ℝ} (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (z : Draw S K) : 0 ≤ drawWeight B h t z :=
  prod_nonneg fun _ _ => rowWeight_nonneg hb ht _ _

theorem wire_slice_fiber (B : Matrix S S ℝ) (h t : ℝ) (u v : Occ S p) (hp : p ≤ K)
    (π : Wiring p) :
    wire (slice p h B t) u v π =
      drawWeight B h t (seatDraw u hp (place v ∘ π)) / seamFactor v := by
  rw [wire, drawWeight_eq]

end Mott
