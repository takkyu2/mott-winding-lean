module

public import Winding.BridgeVolume

/-! # Transferring exposure counts to actual sites, without a bound on occupation -/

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

def badSites (ℓ : Layout H) (m : ℕ) (A : Point → Prop) (δ : Site L) :=
  univ.filter (fun s => home H δ s ∈ Shell.exposed ℓ 500 2 ℓ.blocks A m)

theorem fibres (ℓ : Layout H) (δ : Site L) (X : Point) (Z : Finset (Site L)) :
    (Z.filter (fun s => home H δ s = X)).card ≤ H^3 := by
  rw [← tiles_card H X]
  refine card_le_card_of_injOn (fun s => coords (s-δ))
    (fun _ h => (mem_tiles ℓ.width).mpr (mem_filter.mp h).2) ?_
  exact fun _ _ _ _ he => sub_left_inj.mp (coords_inj L he)

theorem bad_bound (hc : Climb ℓ g u z L) (ht : Tame ℓ A) (hm : 8192 ≤ m) (δ : Site L) :
    (badSites ℓ m A δ).card * ℓ.b^m ≤ L^3 := by
  have hs : (badSites ℓ m A δ).card ≤ (Shell.exposed ℓ 500 2 ℓ.blocks A m).card * H^3 :=
    count_by (fun s h => (mem_filter.mp h).2) (fun X _ => fibres ℓ δ X _)
  have he := exposure_density hc (by decide : 16 ≤ 500) le_rfl hm (tame_top ht le_rfl)
  refine (Nat.mul_le_mul_right _ hs).trans ?_
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ he).trans ?_
  rw [Layout.blocks,tiles_card,← mul_pow,mul_comm _ H]
  exact Nat.pow_le_pow_left (by have := hc.short; unfold Layout.sideAt at this; omega) _

def risky (ℓ : Layout H) (L m : ℕ) [NeZero L] (As : Index ℓ.b → Point → Prop) :=
  univ.biUnion fun t => badSites ℓ m (As t) (origin L ℓ t)

theorem risk_bound (hc : Climb ℓ g u z L) {As : Index ℓ.b → Point → Prop}
    (ht : ∀ t, Tame ℓ (As t)) (hm : 8192 ≤ m) :
    (risky ℓ L m As).card * ℓ.b^m ≤ charts ℓ.b * L^3 := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun t _ => bad_bound hc (ht t) hm (origin L ℓ t))).trans_eq ?_
  rw [sum_const,smul_eq_mul,card_univ,card]

end Mott.Wind.Bridge
