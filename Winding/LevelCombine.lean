module

public import Winding.LevelMass

/-! # Summing the cost of moving mass between daughters -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}
variable {δ w : ℝ}
open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {T : Finset α} {p : α} {c : Toss ι} (h : ι → ℝ) (q : α → ℝ)

variable {ρ : α → ℝ}


def chargeCost (K : ℝ) := 10 + 4*K

theorem combine (hb : D.Built) (hc : loop (D.run c) p = T)
    (hL : 0 < L) (hH : halfNorm D h T = H) (hp : 0 ≤ H)
    (hρ : Distribution ρ) (hK : 0 ≤ K)
    (hk : ∀ x ∈ T, ρ x ≠ 0 → resistance D T p p x ≤ K)
    {F G : Finset α → ℝ} (hv : 0 ≤ v)
    (hle : ∀ B ⊆ T, F B - 10*v * (flow D T h B ^ 2/(L+H)) -
       4*v*netCharge ρ B ≤ G B) :
    twins D T p F - chargeCost K * v * chance D T p ≤ twins D T p G := by
  have hi : twins D T p (fun B => flow D T h B ^ 2) = chance D T p * H :=
    (isometry D hb hc h).trans (congrArg (_ * ·) hH)
  have hm := mass_resistance D hc hρ hK hk
  have hs := twins_mono D (e := p) (T := T)
    (F := fun B => F B + ((-(10*v)/(L+H)) * flow D T h B ^ 2 +
      (-(4*v))*netCharge ρ B)) (G := G) (by
      intro a _
      refine le_trans (le_of_eq ?_) (hle _ sdiff_subset)
      ring)
  rw [twins_add,twins_add,twins_mul,twins_mul,hi] at hs
  have ht : chance D T p * H / (L+H) ≤ chance D T p := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL.le) (chance_pos D hc).le
  refine le_trans ?_ hs
  unfold chargeCost
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left hm hv,mul_le_mul_of_nonneg_left ht hv]

theorem unconditional (hb : D.Built) (hc : loop (D.run c) p = T)
    (hL : 0 < L) (hH : halfNorm D h T = H) (hp : 0 ≤ H)
    (hρ : Distribution ρ) (hK : 0 ≤ K)
    (hk : ∀ x ∈ T, ρ x ≠ 0 → resistance D T p p x ≤ K) (δ x : ℝ) (n : ℕ) :
    -(chargeCost K * chance D T p) ≤ twins D T p (payment D h ρ δ L H x n T) := by
  have he : twins D T p (fun _ => 0) = 0 := by simp [twins,Weighted.eval_const]
  rw [← zero_sub,← he]
  conv_lhs => rhs; lhs; rw [← mul_one (chargeCost K)]
  refine combine D h hb hc hL hH hp hρ hK hk zero_le_one ?_
  intro B hs
  have ht := (mass_add (ρ := ρ) hs).le.trans (hρ.le T)
  simpa only [zero_sub,mul_one,payment] using
    shared_global hL hp (hρ.nonneg _) (hρ.nonneg _) ht δ n x (flow D T h B)

end Mott.Wind.Level
