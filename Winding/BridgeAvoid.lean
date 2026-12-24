module

public import Winding.BridgeExposed

/-! # The fraction of root sites after excluding all large nearby failures -/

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

variable {As Es : Index ℓ.b → Point → Prop} {Z : Finset (Site L)}
def banned (ℓ : Layout H) (L m : ℕ) [NeZero L] (As Es : Index ℓ.b → Point → Prop) :=
  risky ℓ L m As ∪ risky ℓ L m Es

def clearOf (ℓ : Layout H) (A : Point → Prop) (m : ℕ) (x : Point) :=
  x ∈ ℓ.blocks → beyond ℓ.b 500 2 ℓ.blocks A ℓ.n m x

theorem avoids (hs : s ∉ banned ℓ L m As Es) (t : Index ℓ.b) :
    clearOf ℓ (As t) m (home H (origin L ℓ t) s) ∧
    clearOf ℓ (Es t) m (home H (origin L ℓ t) s) := by
  have h (F : Index ℓ.b → Point → Prop) (hf : s ∉ risky ℓ L m F) :
      clearOf ℓ (F t) m (home H (origin L ℓ t) s) := by
    intro hx
    by_contra hn
    exact hf (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hx,hn⟩⟩⟩)
  exact ⟨h As (fun hh => hs (mem_union_left _ hh)),h Es (fun hh => hs (mem_union_right _ hh))⟩

def factor (H b : ℕ) := (chartCount b * H)^3
def enough (H b m : ℕ) := 8*factor H b*charts b ≤ b^m

omit [NeZero L] in
theorem large (hc : Climb ℓ g u z L) (hZ : stride ℓ^3 ≤ 2*k) :
    L^3 ≤ 2*factor H ℓ.b*k := by
  have ht := Nat.pow_le_pow_left (charts_cover hc) 3
  rw [stepSize,← Nat.mul_assoc,mul_pow] at ht
  exact ht.trans ((Nat.mul_le_mul_left _ hZ).trans_eq (by unfold factor; ring))

theorem survivors (hc : Climb ℓ g u z L) (ha : ∀ t, Tame ℓ (As t)) (he : ∀ t, Tame ℓ (Es t))
    (hm : 8192 ≤ m) (h₀ : enough H ℓ.b m) (hZ : stride ℓ^3 ≤ 2*Z.card) :
    L^3 ≤ 4*factor H ℓ.b*(Z \ banned ℓ L m As Es).card := by
  let V := banned ℓ L m As Es
  have h₁ : V.card * ℓ.b^m ≤ 2*charts ℓ.b*L^3 := by
    refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
    rw [add_mul]
    exact (Nat.add_le_add (risk_bound hc ha hm) (risk_bound hc he hm)).trans_eq (by ring)
  have h₂ : 4*factor H ℓ.b*V.card ≤ L^3 := by
    have ht := (Nat.mul_le_mul_left V.card h₀).trans h₁
    apply Nat.le_of_mul_le_mul_left _ (by unfold charts; positivity : 0 < 2*charts ℓ.b)
    refine le_trans ?_ ht
    exact le_of_eq (by ring)
  have h₃ : Z.card ≤ (Z \ V).card + V.card :=
    le_trans (card_le_card (show Z ⊆ (Z \ V) ∪ V by grind)) (card_union_le _ _)
  have h₄ := (large hc hZ).trans (Nat.mul_le_mul_left _ h₃)
  change L^3 ≤ 4*factor H ℓ.b*(Z \ V).card
  nlinarith only [h₂,h₄]

end Mott.Wind.Bridge
