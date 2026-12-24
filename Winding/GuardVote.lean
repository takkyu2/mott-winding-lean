module

public import Winding.GuardLocal

/-! # Averaging over every possible binary witness without paying for its size -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots Shell Probe
variable {H L b k m : ℕ} {ℓ : Layout H} {X Y x y : Point} {A E : Point → Prop}
  {U : Finset Point} {C : ℝ} {anchor : Prop}
variable {α : Type} [Fintype α] {K : Point → Finset α} {F : Finset α → Point → Prop}
  {T V : Finset α}

def vote (U : Finset Point) (E : Point → Prop) :=
  (∑ x ∈ U, flag (E x)) / (U.card / 2:ℝ)

theorem vote_nonneg (U : Finset Point) (E : Point → Prop) : 0 ≤ vote U E :=
  div_nonneg (sum_nonneg fun _ _ => flag_nonneg _) (by positivity)

theorem vote_zero (h : scar 1 E U) : vote U E = 0 := by
  rw [vote,sum_eq_zero (fun x hx => flag_zero (scar_one.mp h x hx)),zero_div]

theorem vote_full (h : ¬scar 2 E U) : 1 ≤ vote U E := by
  have ht := card_filter_add_card_filter_not (s := U) E
  unfold scar at h
  have hh : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [vote,flag_count,le_div_iff₀ (by positivity),one_mul,div_le_iff₀ (by norm_num)]
  exact_mod_cast (by omega : U.card ≤ (U.filter E).card*2)

theorem cost_vote (hF : localTest K F) (hk : ∀ X, ((K X).card:ℝ) ≤ C)
    (hu : U ∈ arena b k X) :
    Increasing (fun T => vote U (F T)) (2*C) := by
  have ha (x) : Increasing (fun T => flag (F T x)) C :=
    cost_flag (S := K x) (fun _ _ => hF _ _ x) (hk x)
  have hh : Increasing (fun T => ∑ x ∈ U, flag (F T x)) (U.card/2*(2*C)) := by
    have he := inc_total (I := U) (a := fun x T => flag (F T x)) (b := fun _ => C)
      (fun x _ => ha x)
    rw [sum_const,nsmul_eq_mul] at he
    rwa [show U.card/2*(2*C) = U.card*C by ring]
  have ho : 0 < (U.card:ℝ)/2 := by rw [(arena_spec hu).1]; positivity
  simpa only [vote,add_zero] using hh.ratio ho 0

end Mott.Wind.Guard
