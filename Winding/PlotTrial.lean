module

public import Winding.PlotPrice

/-! # A bound for a prescribed sparse set of misses together with excess density -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V W : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}

def allowance (D ε : ℝ) (U : Finset Point) (t : ℕ) : ℝ :=
  D * (ε^15)^U.card * (1/128)^t

theorem allowance_nn (hd : 0 ≤ D) (he : 0 < ε) (U : Finset Point) (t : ℕ) :
    0 ≤ allowance D ε U t := by unfold allowance; positivity

theorem trial_bound (h : Climb ℓ g u z L) (e : FineRate ℓ.b ε)
    (hd : 0 ≤ D) (hk : k ≤ ℓ.n) (hu : Spread ℓ.b ℓ.n 1 U)
    (he : U.card + 2^k + t ≤ ℓ.capacity)
    (ih : ∀ S, Spread ℓ.b ℓ.n 1 S → S.card + t ≤ ℓ.capacity →
      P.event (already ℓ k test S) ≤ allowance D ε S t) (X : Point) :
    P.event (trial ℓ k test U X) ≤ density ℓ.b k * allowance D ε U (t+2^k) := by
  have hb := h.radix.wide
  have hp := e.pos
  by_cases hx : room ℓ U X
  · let F := fun W ω => ∃ V ∈ lots W, already ℓ k test (U ∪ V) ω
    have hf (ω) (_ : ω ∈ P.dom) (hω : trial ℓ k test U X ω) :
        ∃ W ∈ arena ℓ.b k X, F W ω := by
      obtain ⟨⟨ha,hu⟩,_,W,hw,V,hv,hm⟩ := hω
      exact ⟨W,hw,V,hv,ha,fun x hx => (mem_union.mp hx).elim (hu x) (hm x)⟩
    have hh W (hw : W ∈ arena ℓ.b k X) :
        P.event (F W) ≤ allowance D ε U t * (2*ε^7)^(2^k) := by
      refine lots_price e (allowance_nn hd hp U t) hw P
        (fun V => already ℓ k test (U ∪ V)) (fun _ _ h => h) ?_
      intro V hv
      obtain ⟨hs,hv',hc⟩ := add_witness (by omega : 2 ≤ ℓ.b) hk hu he hx hw hv
      refine (ih _ hs hv').trans_eq ?_
      unfold allowance
      rw [hc,pow_add]
      ring
    refine (P.event_union _ F hf).trans ((sum_le_sum hh).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    refine (price_sum hb e (allowance_nn hd hp U t) X k).trans_eq ?_
    unfold allowance
    rw [pow_add,mul_assoc (D*_)]
  have h₀ : P.event (trial ℓ k test U X) = 0 := by
    simp [Weighted.event,Weighted.eval,trial,hx]
  rw [h₀]
  exact mul_nonneg (density_pos ℓ.base_pos _).le (allowance_nn hd hp _ _)

theorem repeated (h : Climb ℓ g u z L) (e : FineRate ℓ.b ε)
    (hr : Rare ℓ.b ℓ.n 1 P test D (ε^15)) (hk : k ≤ ℓ.n)
    (r : ℕ) (hu : Spread ℓ.b ℓ.n 1 U) (hc : U.card + r*2^k ≤ ℓ.capacity) :
    P.event (already ℓ k test U) ≤ allowance D ε U (r*2^k) := by
  induction r generalizing U with
  | zero =>
    have hh := hr.bound (Nat.zero_le ℓ.n) hu
    have hz : raised ℓ.b 0 test = test := by funext ω X; exact propext ready_zero
    simp only [hz,pow_zero,one_mul] at hh
    refine (P.event_mono (B := misses test U) (fun _ _ h => h.2)).trans ?_
    simpa [allowance] using hh
  | succ r ih =>
    rw [Nat.succ_mul] at hc ⊢
    exact charged_bound (U := U) h hk (by simpa [Layout.capacity] using hu.size) (trial_bound (t := r*2^k) h e hr.scale hk hu (by omega) (fun _ => ih))

end Mott.Wind.Plots
