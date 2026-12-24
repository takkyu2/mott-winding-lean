module

public import Winding.Work

/-! # Periodic summation by parts on one open-sided slice

The only surviving term is the seam with coefficient one, times the
difference of the constant boundary heights. The vertical terms in the
uppermost row have zero coefficient.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {W : ℕ} (h U : Fin L → ℕ → ℝ)

def line (x : Fin L) : ℝ := flag (x.val + 1 = L)

def work (x : Fin L) (y : ℕ) :=
  (h x (y+1) - h x y) * (U x y - U (finRotate L x) y + line x) +
  (h x (y+1) - h (finRotate L x) (y+1)) * (U (finRotate L x) y - U (finRotate L x) (y+1))

def horizontal (x : Fin L) (y : ℕ) := (h x (y+1) - h x y)*U x y
def vertical (x : Fin L) (y : ℕ) :=
  (h (finRotate L x) y - h x y)*U (finRotate L x) y + h x y*line x

theorem split_work (x : Fin L) (y : ℕ) :
    work h U x y = (horizontal h U x y - horizontal h U (finRotate L x) y) +
      (vertical h U x (y+1) - vertical h U x y) := by
  unfold work horizontal vertical
  ring

theorem stokes (hL : 0 < L) (h₀ : ∀ x, h x 0 = 0) (hW : ∀ x, h x W = A) :
    ∑ y ∈ range W, ∑ x, work h U x y = A := by
  have hy (y : ℕ) : ∑ x, work h U x y =
      (∑ x, vertical h U x (y+1)) - ∑ x, vertical h U x y := by
    simp_rw [split_work,sum_add_distrib,sum_sub_distrib]
    have he := Equiv.sum_comp (finRotate L) (fun x => horizontal h U x y)
    rw [he,sub_self,zero_add]
  simp_rw [hy]
  rw [sum_range_sub (fun y => ∑ x, vertical h U x y)]
  simp only [vertical,h₀,hW,sub_self,zero_mul,zero_add,sum_const_zero,sub_zero]
  let t := (⟨L-1,by omega⟩ : Fin L)
  have he (x : Fin L) : x.val + 1 = L ↔ x = t := by
    constructor
    · intro hx; apply Fin.ext; unfold t; dsimp; omega
    · rintro rfl; unfold t; dsimp; omega
  simp [line,flag,he]

end Passage
end Mott.Wind
