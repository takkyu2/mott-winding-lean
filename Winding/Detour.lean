module

public import Winding.OnRow

/-! # A contact and a detour around the missing labels

Adapted from Mott/Track.lean and Mott/LocalBound.lean with the fixed-wire loss.
-/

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
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

theorem contact (ho : Ordered B α) (hw : Observed (D.board α) D.c f 0 word V)
    (hf : ∀ q, Interior q 2 → localName (B := B) H δ s (f q))
    (hu : Interior u (V+2)) (hq : Interior q (V+2))
    (hh : D.active (0,0) (f u)) (hh' : D.active (0,0) (f q))
    (hd : 0 ≤ ρ) (ht : 2*D.tab H s ≤ ρ^2) (hm : Contact word u q) :
    |D.reading δ (0,0) (f u) - D.reading δ (0,0) (f q)| ≤ (2*V+1:ℝ)*ρ := by
  obtain ⟨l,j,ha,hb⟩ := hw.find_contact hu hq hm
  obtain ⟨hr,hu'⟩ := D.drift ho hw hf hu hh hd ht l
  obtain ⟨hr',hq'⟩ := D.drift ho hw hf hq hh' hd ht l
  have hv := hf _ (hu.shift (Nat.add_le_add_right (hw.pace.prefix l.val u) 2))
  have hz := hf _ (hq.shift (Nat.add_le_add_right (hw.pace.prefix l.val q) 2))
  have hg := D.touch_gap hv.valid hz.valid hr hr' ha hb
  have he := Real.sqrt_le_sqrt (hg.trans ((mul_le_mul_of_nonneg_left
    (D.local_cost hv ha) zero_le_two).trans ht))
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq hd] at he
  rw [abs_sub_comm] at hq'
  refine (abs_sub_le _ (D.potential α δ (0,l) (f (ride (word.take l.val) u))) _).trans ?_
  refine le_trans (add_le_add hu' ((abs_sub_le _ _ _).trans (add_le_add he hq'))) ?_
  exact le_of_eq (by ring)

theorem detour [NeZero T] (ho : Ordered B α)
    (hv : View (D.board α) f histo P) (hc : Clocked (D.board α))
    (hf : ∀ q, Interior q 2 → localName (B := B) H δ s (f q))
    (hs : Slow (forwardList histo 0) V) (hw : Working histo P (scanRow 0) k₀ a₀ D.c)
    (hu : Interior u (9*V+2)) (hq : separation u q ≤ V)
    (hm : D.active (0,0) (f u)) (hm' : D.active (0,0) (f q))
    {A : Finset (Site T)} (ha : A.card+2 ≤ k₀)
    (he : ∀ v, separation u v ≤ 8*V → (v ∈ A ↔ ¬D.active (0,0) (f v))) :
    (D.reading δ (0,0) (f u) - D.reading δ (0,0) (f q))^2 ≤
      travelCost V a₀ * D.tab H s := by
  obtain ⟨y,hp,hg⟩ := hw
  have hw' := hv.observe hc hp hs
  let W := fun v => separation u v ≤ 8*V ∧ D.active (0,0) (f v)
  let r := Real.sqrt (2*D.tab H s)
  have hd : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r^2 = 2*D.tab H s := Real.sq_sqrt (mul_nonneg zero_le_two (D.tab_pos _ _))
  have hh : Chime.Bound (filmWord histo 0 y) W (fun v => D.reading δ (0,0) (f v)) ((2*V+1:ℝ)*r) := by
    intro v z hv hz hc'
    have hv' := hv.1
    have hz' := hz.1
    exact D.contact ho hw' hf (hu.shift (by omega)) (hu.shift (by omega))
      hv.2 hz.2 hd hr.ge hc'
  have h₁ : u ∉ A := fun h => (he u (by simp)).mp h hm
  have h₂ : q ∉ A := fun h => (he q (by omega)).mp h hm'
  have hv := hg.detour hw'.pace (mul_nonneg (by positivity) hd) hh ha
    (fun z h h' => ⟨h,by_contra fun hz => h' ((he z h).mpr hz)⟩) h₁ h₂ hq
  have hz := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,← mul_assoc,mul_pow,hr] at hz
  exact hz.trans_eq (mul_assoc _ _ _).symm

end Signal
end Mott.Wind
