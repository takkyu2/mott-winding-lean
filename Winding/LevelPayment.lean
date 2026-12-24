module

public import Winding.LevelCombine

/-! # A parent response for the test restricted to macroscopic daughters -/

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


theorem payment_gain (hb : D.Built) (hc : loop (D.run c) p = univ)
    (hL : 0 < L) (hK : 0 < K) (hH : halfNorm D h univ = H) (hp : 0 < H)
    (hρ : Distribution ρ)
    (hk : ∀ x y, signed D univ h x ≠ 0 → signed D univ h y ≠ 0 →
       resistance D univ p x y ≤ K)
    (hk' : ∀ x ∈ univ, ρ x ≠ 0 → resistance D univ p p x ≤ K)
    (δ : ℝ) (hv : 0 < v) (hv' : v ≤ 1) (hx : x^2 ≤ v^2*L)
    (hn : width L (12*K*H) ≤ level L n) :
    netCharge ρ univ * (chance D univ p * H / 2 / price L (12*K*H) H) -
      chargeCost K * v * chance D univ p ≤
      twins D univ p (payment D h ρ δ L H x (n+1) univ) := by
  have hR : 0 ≤ 12*K*H := by positivity
  have he := capped_energy D h hb hc hk hK (hH.symm ▸ hp)
  rw [hH] at he
  have hP := price_pos hL hR hp.le
  let F := fun B => netCharge ρ univ *
    ((price L (12*K*H) H)⁻¹ * cappedSquare (12*K*H) (flow D univ h B))
  refine le_trans ?_ (combine D h hb hc hL hH hp.le hρ hK.le hk' (F := F) hv.le ?_)
  · unfold F
    rw [twins_mul,twins_mul,div_eq_inv_mul (chance D univ p * H / 2)]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity)) (hρ.nonneg univ)) _
  · intro B hs
    have ht := (mass_add (ρ := ρ) hs).le.trans (hρ.le univ)
    have hz := shared_gain hL hp.le hR (hρ.nonneg _) (hρ.nonneg _) ht δ hv hv' hx hn
      (flow D univ h B)
    rw [mass_add hs,div_eq_inv_mul (cappedSquare _ _)] at hz
    exact hz

end Mott.Wind.Level
