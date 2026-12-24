module

public import Winding.BridgeCommon

/-! # An overlap segment for a translation by one chart stride -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Bridge
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G A' E' : Point → Prop}
open Shell
variable {f f' : ℕ → Point} {J : Finset ℕ} {i : Axis}

def diagonal (p : Point) (k : ℕ) : Point := fun j => p j + k

theorem segment (hc : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2)
    (hp : ∀ j, 2*ℓ.b^ℓ.d + stride ℓ ≤ p j ∧ p j ≤ 2*ℓ.b^ℓ.d + 2*stride ℓ) :
    Segment ℓ (diagonal p) p := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i _ j _ m h₁ h₂ q
    unfold diagonal; omega
  · intro i _ j _ he
    have := congrFun he 0
    unfold diagonal at this; omega
  · intro i hi j
    unfold diagonal; omega
  intro x hx
  apply cube_mem.mpr
  intro j
  have h₀ := (mem_ball.mp hx) j
  have h₁ := hp j
  have h₂ := chunk_le ℓ.base_pos ℓ.n
  have h₃ := overlap_room hc
  have h₄ := chunk_pos ℓ.base_pos ℓ.n
  simp only [ho]
  unfold stride at *
  omega

def start (ℓ : Layout H) : Point := fun _ => 2*ℓ.b^ℓ.d + stride ℓ

theorem overlap (hc : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2)
    (ha : calm ℓ A) (he : calm ℓ E) (ha' : calm ℓ A') (he' : calm ℓ E')
    (hi : a ≤ stride ℓ) (i : Axis) :
    ∃ X, clean ℓ A E (shift i a X) ∧ clean ℓ A' E' X := by
  have h₁ : Segment ℓ (diagonal (start ℓ)) (start ℓ) :=
    segment hc ho (fun _ => by unfold start; omega)
  have h₂ : Segment ℓ (diagonal (shift i a (start ℓ))) (shift i a (start ℓ)) :=
    segment hc ho (fun j => by simp only [start,shift]; split <;> omega)
  obtain ⟨k,_,h₃,h₄⟩ := common (plenty hc) ha he ha' he' h₂ h₁
  refine ⟨_,?_,h₄⟩
  have heq : shift i a (diagonal (start ℓ) k) = diagonal (shift i a (start ℓ)) k :=
    funext fun j => by simp only [diagonal,shift]; omega
  rwa [heq]

end Mott.Wind.Bridge
