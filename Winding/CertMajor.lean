module

public import Winding.CertScreen

/-! # Row and column costs of reading the microscopic voltage differences -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}


variable {U U' Z Z' : Finset (Port p n m)} {e e' : Samples ℓ}
  {A₁ A₂ : Finset (Samples ℓ)}

def cover (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) :=
  (nearby 1 s).biUnion (D.links α H ℓ.B)

def majorant (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) (j : B.Mark) : ℝ :=
  if j ∈ D.cover α ℓ s then fixedPrice ℓ else 0

def rowPrice (ℓ : Layout H) :=
  vicinityVolume 1 * (vicinityVolume H * ℓ.B) * fixedPrice ℓ

def columnPrice (ℓ : Layout H) := vicinityVolume (H+1) * fixedPrice ℓ

theorem rowPrice_nn (ℓ : Layout H) : 0 ≤ rowPrice ℓ := by
  unfold rowPrice vicinityVolume
  positivity

theorem columnPrice_nn (ℓ : Layout H) : 0 ≤ columnPrice ℓ := by
  unfold columnPrice vicinityVolume
  positivity

omit [NeZero L] in
theorem majorant_nn (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) (j : B.Mark) :
    0 ≤ D.majorant α ℓ s j := by unfold majorant; split <;> positivity

theorem majorant_upper (α : Stamp N M ≃ τ) (ℓ : Layout H) (s t : Site L)
    (ht : separation s t ≤ 1) (U : Finset (Port p n m)) (j : B.Mark) :
    |D.coeff α ℓ s t U j| ≤ D.majorant α ℓ s j := by
  have hb := D.coeff_box α ℓ s t U
  unfold majorant
  split
  next => exact hb.1 j
  next hn =>
    suffices he : j ∉ D.links α H ℓ.B s ∪ D.links α H ℓ.B t by rw [hb.2 j he,abs_zero]
    intro hj
    apply hn
    rcases mem_union.mp hj with h|h
    · exact mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,by simp⟩,h⟩
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,by omega⟩,h⟩

theorem row_le (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) :
    ∑ j, D.majorant α ℓ s j ≤ rowPrice ℓ := by
  have hh : ((D.cover α ℓ s).card : ℝ) ≤ vicinityVolume 1 * (vicinityVolume H * ℓ.B) :=
    (Cert.union_size (nearby 1 s) _ (D.links_size α H ℓ.B)).trans
      (mul_le_mul_of_nonneg_right (nearby_le _ _) (by unfold vicinityVolume; positivity))
  have he := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (fixedPrice ℓ))
  simpa [rowPrice,majorant] using he

theorem column_le (α : Stamp N M ≃ τ) (ℓ : Layout H) (j : B.Mark) :
    ∑ s, D.majorant α ℓ s j ≤ columnPrice ℓ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (vicinity_size (H+1) (B.path j).y)
    (Nat.cast_nonneg (fixedPrice ℓ)))
  rw [sum_mul]
  refine sum_le_sum fun s _ => ?_
  unfold majorant
  split
  next h =>
    obtain ⟨t,ht,hj⟩ := mem_biUnion.mp h
    have he := (sep_triangle _ _ _).trans (Nat.add_le_add (mem_filter.mp ht).2 (D.links_near hj))
    rw [vicinity_one (by omega : separation s (B.path j).y ≤ 16*(H+1)),one_mul]
  exact mul_nonneg (vicinity_pos _ _ _) (Nat.cast_nonneg _)

end Signal
end Mott.Wind
