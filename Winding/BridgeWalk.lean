module

public import Winding.BridgeIndex

/-! # Uniformly bounded walks of translated charts and their inner cover -/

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
variable [NeZero L] {s t₀ δ : Site L}

structure Walk (L : ℕ) [NeZero L] (ℓ : Layout H) (t : Index ℓ.b) (f : ℕ → Index ℓ.b) : Prop where
  start : f 0 = 0
  finish : f (length t) = t
  step : ∀ k < length t, ∃ i, origin L ℓ (f (k+1)) =
    origin L ℓ (f k) + offset L i (stepSize ℓ)

theorem walk (L : ℕ) [NeZero L] (ℓ : Layout H) (t : Index ℓ.b) :
    ∃ f, Walk L ℓ t f := by
  suffices ∀ n, length t ≤ n → ∃ f, Walk L ℓ t f from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    intro hn
    by_cases ht : t = 0
    · subst t; exact ⟨fun _ => 0,rfl,rfl,by simp [length_zero]⟩
    obtain ⟨t',he,i,hi⟩ := previous (L := L) t ht
    obtain ⟨f,hf⟩ := ih (length t') (by omega) t' le_rfl
    let v := fun j => if j ≤ length t' then f j else t
    refine ⟨v,by simp [v,hf.start],by simp [v,he],?_⟩
    intro k hk
    rcases lt_or_eq_of_le (by omega : k ≤ length t') with h|h
    · simpa only [v,ite_eq_left h.le,ite_eq_left (Nat.succ_le_of_lt h)] using hf.step k h
    subst k
    exact ⟨i,by simpa [v,hf.finish] using hi⟩

omit [NeZero L] in
theorem central_middle (hc : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2) (hn : 8192 ≤ ℓ.n)
    (hs : Passage.middle ℓ s δ) : Shell.central ℓ (Plots.home H δ s) := by
  intro X hx
  have hh := mem_ball.mp hx
  have h₁ : window ℓ.b 32 ℓ.n ≤ reach ℓ.b ℓ.n := by
    apply Nat.pow_le_pow_right ℓ.base_pos
    have := Nat.mul_le_mul_right ℓ.n hn
    omega
  have h₂ := overlap_room hc
  have h₃ := reach_pos ℓ.base_pos ℓ.n
  have hv := Passage.child_near (y := corner H X) ℓ.width
    (show Near (window ℓ.b 32 ℓ.n) (parent H (coords (s-δ))) (parent H (corner H X)) by
      rw [parent_corner ℓ.width]; exact hh)
  have ht : H*(window ℓ.b 32 ℓ.n+1) ≤ stepSize ℓ/2 := by
    have := Nat.mul_le_mul_left H (by omega : 2*(window ℓ.b 32 ℓ.n+1) ≤ stride ℓ)
    rw [Nat.mul_left_comm H] at this
    unfold stepSize; omega
  simpa only [parent_corner ℓ.width] using Passage.middle.inside hc ho hs (hv.mono ht)

theorem cover (hc : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2) (hn : 8192 ≤ ℓ.n)
    (s : Site L) : ∃ t, Shell.central ℓ (Plots.home H (origin L ℓ t) s) := by
  obtain ⟨t,hs⟩ := middle hc s
  exact ⟨t,central_middle hc ho hn hs⟩

end Mott.Wind.Bridge
