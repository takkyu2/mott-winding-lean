module

public import Mott.Mesh

/-! # Fresh slot numbers at a cut, with exact finite normalization
The permutation carried by a path is composed across cuts. -/

@[expose] public section
noncomputable section

open Classical Finset Equiv Matrix
namespace Mott
variable {S : Type} [Fintype S] [DecidableEq S] {p : ℕ}

abbrev Slots (u : Occ S p) := Σ a, Fin (number u a)

def frame (u : Occ S p) : Fin p ≃ Slots u :=
  Fintype.equivOfCardEq (by simp [Slots, number_sum])

def place (u : Occ S p) : Config S p := fun i => (frame u i).1

@[simp] theorem occupation_place (u : Occ S p) : occupation (place u) = u := by
  apply occ_ext
  intro a
  let d : {p : Σ b, Fin (number u b) // p.1 = a} ≃ Fin (number u a) :=
    { toFun := fun p => p.2 ▸ p.1.2
      invFun := fun j => ⟨⟨a, j⟩, rfl⟩
      left_inv := by rintro ⟨⟨b, j⟩, (h : b = a)⟩; subst b; rfl
      right_inv := by intro j; rfl }
  exact (Fintype.card_congr (((frame u).subtypeEquivOfSubtype
    (p := fun p => p.1 = a)).trans d)).trans (Fintype.card_fin _)

theorem sum_place (u : Occ S p) (f : Config S p → ℝ) :
    ∑ τ : Wiring p, f (place u ∘ τ) / (seamFactor u : ℝ) = ∑ x ∈ labels u, f x := by
  have hp : (seamFactor u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (seamFactor_pos _).ne'
  rw [← sum_div, seam_sum (place u), occupation_place, mul_div_cancel_left₀ _ hp]

theorem sum_places (f : Config S p → ℝ) :
    ∑ x, f x = ∑ u : Occ S p, ∑ τ : Wiring p, f (place u ∘ τ) / (seamFactor u : ℝ) := by
  simp_rw [sum_place]
  exact (sum_fiberwise univ occupation f).symm

abbrev LabelKernel (S : Type) (p : ℕ) := Matrix (Config S p) (Config S p) ℝ

def Anonymous (K : LabelKernel S p) : Prop :=
  ∀ (x y : Config S p) (τ : Wiring p), K (x ∘ τ) (y ∘ τ) = K x y

theorem slice_anonymous (p : ℕ) (h t : ℝ) (B : Matrix S S ℝ) : Anonymous (slice p h B t) := by
  intro x y τ
  rw [slice_apply, slice_apply, occupation_comp, parallelStep, of_apply, of_apply]
  exact congrArg _ (Equiv.prod_comp τ fun i =>
    (if x i = y i then 1 else 0) + t * B (x i) (y i))

omit [DecidableEq S] in
theorem Anonymous.mul {K J : LabelKernel S p} (hk : Anonymous K) (hj : Anonymous J) :
    Anonymous (K * J) := by
  intro x y τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let e : Config S p ≃ Config S p := Equiv.arrowCongr τ.symm (Equiv.refl S)
  rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun z _ => congrArg₂ (· * ·) (hk x z τ) (hj z y τ)

theorem Anonymous.pow {K : LabelKernel S p} (hk : Anonymous K) (m : ℕ) : Anonymous (K ^ m) := by
  induction m with
  | zero =>
    intro x y τ
    have he : x ∘ τ = y ∘ τ ↔ x = y := τ.surjective.injective_comp_right.eq_iff
    simp [Matrix.one_apply, he]
  | succ _ ih => rw [pow_succ]; exact ih.mul hk

/-- A local step records the actual permutation from the input slots to the
output slots. The factorial is the conditional uniform choice of arrival order. -/
def wire (K : LabelKernel S p) (u v : Occ S p) (π : Wiring p) : ℝ :=
  K (place u) (place v ∘ π) / seamFactor v

theorem wire_mul (K : LabelKernel S p) {J : LabelKernel S p} (hj : Anonymous J)
    (u v : Occ S p) (π : Wiring p) :
    wire (K * J) u v π =
      ∑ z, ∑ τ, wire K u z τ * wire J z v (π * τ⁻¹) := by
  rw [wire, Matrix.mul_apply, sum_places, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun τ _ => ?_
  have h := hj (place z) (place v ∘ (π * τ⁻¹ : Wiring p)) τ
  have hh : place v ∘ (π * τ⁻¹) ∘ τ = place v ∘ π := by
    ext i; simp
  rw [Function.comp_assoc, hh] at h
  rw [wire, wire, h]
  ring

theorem wire_sum (K : LabelKernel S p) (u v : Occ S p) :
    ∑ π, wire K u v π = ∑ y ∈ labels v, K (place u) y :=
  sum_place v (K (place u))

end Mott
