module

public import Winding.DetectCorrection

/-! # A mean gain and error estimate on the splits of any parent -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}

theorem balance (hb : D.Built) (hc : loop (D.run c) p = T)
    (hL : 0 < L) (hH : halfNorm D h T = H) (hp : 0 ≤ H)
    {F G : Finset α → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hle : ∀ B ⊆ T, F B - u * (flow D T h B ^ 2/(L+H)) -
       4*v*netCharge ρ B ≤ G B) :
    twins D T p F - u * chance D T p - 4*v*twins D T p (netCharge ρ) ≤ twins D T p G := by
  have hi : twins D T p (fun B => flow D T h B ^ 2) = chance D T p * H :=
    (isometry D hb hc h).trans (congrArg (_ * ·) hH)
  have hs := twins_mono D (e := p) (T := T)
    (F := fun B => F B + ((-u/(L+H)) * flow D T h B ^ 2 +
      (-(4*v))*netCharge ρ B)) (G := G) (by
      intro a _
      refine le_trans (le_of_eq ?_) (hle _ sdiff_subset)
      ring)
  rw [twins_add,twins_add,twins_mul,twins_mul,hi] at hs
  have ht : chance D T p * H / (L+H) ≤ chance D T p := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL.le) (chance_pos D hc).le
  refine le_trans ?_ hs
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left ht hu]

theorem paid_gain (hb : D.Built) (hc : loop (D.run c) p = T)
    (hL : 0 < L) (hK : 0 < K) (hH : halfNorm D h T = H) (hp : 0 < H)
    (hρ : Distribution ρ) (hk : exposure D p T h ≤ K * H)
    (δ : ℝ) (hv : 0 < v) (hv' : v ≤ 1) (hx : x^2 ≤ v^2*L)
    (hn : width L (12*K*H) ≤ level L n) :
    netCharge ρ T * (chance D T p * H / 2 / price L (12*K*H) H) -
      10*v*chance D T p - 4*v*twins D T p (netCharge ρ) ≤
      twins D T p (payment D h ρ δ L H x (n+1) T) := by
  have hR : 0 ≤ 12*K*H := by positivity
  have he := Sector.support_cap D h hb hc (hH.symm ▸ hk) hK (hH.symm ▸ hp)
  rw [hH] at he
  have hP := price_pos hL hR hp.le
  let F := fun B => netCharge ρ T *
    ((price L (12*K*H) H)⁻¹ * cappedSquare (12*K*H) (flow D T h B))
  refine le_trans ?_ (balance D h hb hc hL hH hp.le (F := F) (u := 10*v) (v := v) (ρ := ρ) (by positivity) ?_)
  · unfold F
    rw [twins_mul,twins_mul,div_eq_inv_mul (chance D T p * H / 2)]
    exact sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity)) (hρ.nonneg _)) _) _
  · intro B hs
    have ht := (mass_add (ρ := ρ) hs).le.trans (hρ.le T)
    have hz := shared_gain hL hp.le hR (hρ.nonneg _) (hρ.nonneg _) ht δ hv hv' hx hn
      (flow D T h B)
    rw [mass_add hs,div_eq_inv_mul (cappedSquare _ _)] at hz
    exact hz

end Mott.Wind.Detect
