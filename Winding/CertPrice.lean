module

public import Winding.CertMajor

/-! # Variation of the edge coefficients under disjoint additions to an arbitrary support -/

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

def localCost (ℓ : Layout H) :=
  1 + screenCost ℓ + rowPrice ℓ + columnPrice ℓ + screenCost ℓ * (2 * rowPrice ℓ)

theorem cost_bounds (ℓ : Layout H) :
    0 < localCost ℓ ∧ screenCost ℓ ≤ localCost ℓ ∧ rowPrice ℓ ≤ localCost ℓ ∧
    columnPrice ℓ ≤ localCost ℓ ∧ screenCost ℓ * (2 * rowPrice ℓ) ≤ localCost ℓ := by
  have hs := screenCost_pos ℓ
  have hr := rowPrice_nn ℓ
  have hc := columnPrice_nn ℓ
  have := mul_nonneg hs (mul_nonneg zero_le_two hr)
  unfold localCost
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem coeff_shift (α : Stamp N M ≃ τ) (ℓ : Layout H) (s t : Site L) (ht : separation s t ≤ 1)
    (U Z : Finset (Port p n m)) :
    ∑ j, |D.coeff α ℓ s t U j - D.coeff α ℓ s t Z j| ≤ 2 * rowPrice ℓ := by
  calc
    _ ≤ ∑ j, (D.majorant α ℓ s j + D.majorant α ℓ s j) := by
      refine sum_le_sum fun j _ => (abs_sub _ _).trans ?_
      exact add_le_add (D.majorant_upper α ℓ s t ht U j) (D.majorant_upper α ℓ s t ht Z j)
    _ ≤ _ := by
      rw [sum_add_distrib,two_mul]
      exact add_le_add (D.row_le _ _ _) (D.row_le _ _ _)

theorem coeff_change (α : Stamp N M ≃ τ) (ℓ : Layout H) (s t : Site L) (ht : separation s t ≤ 1) :
    Probe.Changes (D.coeff α ℓ s t) (localCost ℓ) := by
  intro f U _
  refine le_trans (Cert.hits f U (D.screen α ℓ s) _
    (mul_nonneg zero_le_two (rowPrice_nn ℓ)) ?_ ?_) ?_
  · intro Z; exact D.coeff_shift α ℓ s t ht U _
  · intro Z hz
    change (∑ j, |D.coeff α ℓ s t U j - D.coeff α ℓ s t (Cert.merge U Z) j|) = 0
    rw [Cert.merge_eq,D.coeff_same hz U ht]
    simp
  exact (mul_le_mul_of_nonneg_right (D.screen_size α ℓ s) (mul_nonneg zero_le_two
    (rowPrice_nn ℓ))).trans (cost_bounds ℓ).2.2.2.2

end Signal
end Mott.Wind
