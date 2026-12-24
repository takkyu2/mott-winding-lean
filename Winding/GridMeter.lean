module

public import Winding.GridBranch

/-! # Uniform estimates at every contact recorded on the first row -/

@[expose] public section
noncomputable section
open Finset Equiv Filter
namespace Mott.Wind.Grid
set_option synthInstance.maxSize 2048

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal Lines
variable {D D' : Signal B}
variable {T V k₀ a₀ q₀ r₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable {F : Atlas B.Mark p N M H} {A : Point → Prop}
open Probe
variable {J₀ : Finset B.Mark} {j₀ : ↥J} {f₀ : ↥J → ℝ} {x₀ y₀ : Port p n m}

omit [NeZero L] [Fintype τ] in
theorem bound_input (D : Signal B) (hi : B.Input j₀.val v) (hr : 0 ≤ ρ)
    (hf : j₀ ∈ gates (live D J) D.wire → |f₀ j₀| ≤ ρ) :
    |signed (live D J) D.wire f₀ v| ≤ ρ := by
  change v = (live D J).left j₀ ∨ v = (live D J).right j₀ at hi
  rcases hi with rfl|rfl
  · rw [signed_left _ (built D J)]
    split
    · exact hf ‹_›
    rw [abs_zero]; exact hr
  rw [signed_right _ (built D J)]
  split
  · rw [abs_neg]; exact hf ‹_›
  rw [abs_zero]; exact hr

set_option maxHeartbeats 900000 in
omit [Fintype τ] in
theorem Rule.meter (E : Rule D J δ W f₀) (hJ : J₀ ⊆ J) (hr : 0 ≤ ρ)
    (hf : ∀ i ∈ gates (live D J) D.wire, i.val ∈ J₀ → |f₀ i| ≤ ρ) :
    Meter B D.π D.wire W δ J₀ ρ := by
  refine ⟨hr,?_,?_,?_⟩
  · intro l a ht ha hi hv
    have he := D.advances ht (B.contacts.flip_other D.c (markPort D.π l a)
      (fun j h => hi j (.inl h)) (fun j h => hi j (.inr h)))
    have hs := D.inside ha (tick n m l)
    rw [← he,D.moves] at hs
    have hg := E.advance hv ht hs
    rw [signed_other _ _ _ (fun i h => hi i.val (.inl h))
      (fun i h => hi i.val (.inr h)),abs_zero,he] at hg
    exact ⟨he ▸ D.forward hv,(sub_eq_zero.mp (abs_nonpos_iff.mp hg)).symm⟩
  · intro j hj v hi c b ht he hb hv hw
    have hm : (live D J).run (Freeze.slice J c) v = markPort D.π (tick n m (B.path j).a) b :=
      (path_of_input D (hJ hj) hi c).trans ((D.repin (c,D.root)).advances ht he)
    have hs := D.inside hb (tick n m (B.path j).a)
    rw [← hm,physical] at hs
    have hh := E.edge v hv (Freeze.slice J c)
    rw [hm] at hh
    exact (hh hw (D.off_root ht b) hs).trans
      (bound_input (j₀ := ⟨j,hJ hj⟩) D hi hr (fun h => hf _ h hj))
  intro j hj v w hi hi' hv hw
  let i : ↥J := ⟨j,hJ hj⟩
  change v = (live D J).left i ∨ v = (live D J).right i at hi
  change w = (live D J).left i ∨ w = (live D J).right i at hi'
  have hp (h : i ∈ gates (live D J) D.wire) :=
    (E.sides i h).trans (mul_le_mul_of_nonneg_left (hf i h hj) zero_le_two)
  rcases hi with rfl|rfl <;> rcases hi' with rfl|rfl
  · rw [sub_self,abs_zero]; positivity
  · exact hp ((mem_gates _).mpr ⟨hv,hw⟩)
  · rw [abs_sub_comm]; exact hp ((mem_gates _).mpr ⟨hw,hv⟩)
  rw [sub_self,abs_zero]; positivity

end Mott.Wind.Grid
