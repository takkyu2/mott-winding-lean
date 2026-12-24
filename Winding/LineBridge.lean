module

public import Winding.LineAttach

/-! # Short walks through a dense set -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Lines
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal
variable {D D' : Signal B}
variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}

variable {A : Point → Prop} {cost : ℝ} {F : Point → ℝ}

theorem dense (h : ((ball (8*V) x).filter (fun y => ¬A y)).card ≤ V/16) :
    ∃ y, Near (V/16) x y ∧ A y := by
  let f : Fin (V/16+1) → Point := fun u j => x j + u.val
  have hf : Function.Injective f := fun u v he =>
    Fin.ext (Nat.add_left_cancel (congrFun he 0))
  have hn (u : Fin (V/16+1)) : Near (V/16) x (f u) := by
    intro j; unfold f; omega
  by_contra! he
  have hs : univ.image f ⊆ (ball (8*V) x).filter (fun y => ¬A y) := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_ball.mpr ((hn u).mono (by omega)),he _ (hn u)⟩
  have hl := (card_le_card hs).trans h
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at hl
  omega

theorem chosen {z : Point} (h : ∃ y, Near (V/16) z y ∧ A y) :
    Near (V/16) z (BoxGrid.nearby V A z) ∧ A (BoxGrid.nearby V A z) := by
  rw [BoxGrid.nearby]
  split
  next h => exact ⟨Near.refl _ _,h⟩
  exact h.choose_spec

theorem over_occupied {z : Point} (hv : 16 ≤ V)
    (h₁ : Near R x y) (h₂ : Near R x z) (hy : A y) (hz : A z)
    (hd : ∀ t, Near R x t → ∃ u, Near (V/16) t u ∧ A u)
    (hc : ∀ t u, Near (R+V/16) x t → Near (R+V/16) x u → Near (V/3) t u →
      A t → A u → |F t - F u| ≤ cost) : |F y - F z| ≤ ((R+R : ℕ):ℝ)*cost := by
  have he := (h₁.symm.trans h₂).steps (F ∘ BoxGrid.nearby V A) cost (by
    intro t u ht hu h
    have h₃ := ht.near h₁ h₂
    have h₄ := hu.near h₁ h₂
    obtain ⟨hi,ha⟩ := chosen (hd _ h₃)
    obtain ⟨hj,hb⟩ := chosen (hd _ h₄)
    exact hc _ _ (h₃.trans hi) (h₄.trans hj) (((hi.symm.trans h).trans hj).mono (by omega)) ha hb)
  simpa only [Function.comp_apply,BoxGrid.nearby,ite_eq_left hy,ite_eq_left hz] using he

theorem in_box {u v : Site (3*H)} (hu : Interior u R) (h : separation u v ≤ R) :
    Near R (venue H X u) (venue H X v) := by
  intro i
  have := hu i
  have he := (ring_le u v i).trans h
  unfold ringSep Nat.dist at he
  unfold venue
  omega

end Mott.Wind.Lines
