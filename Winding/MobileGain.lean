module

public import Winding.MobileReply

/-! # Counting the cost of all daughter masses only once -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
theorem gain_one {χ : Finset α → ℝ} (hb : D.Built) (hs : Detect.Screen D p ρ δ χ)
    (hL : 0 < L) (ha : 0 < z) (hK : 0 < K) (hw : 0 < w)
    (hρ : Distribution ρ) (hδ : 0 < δ) (hv : 0 < v) (hv' : v ≤ 1) :
    ∀ (T : Finset α), ∀ᶠ n : ℕ in atTop,
      χ T * Detect.gain D q ρ p z K w v L T * chance D T p - 4*v*twins D T p (netCharge ρ) ≤
      χ T * twins D T p (Level.splitTest ρ q δ L (powerAt D q p T) (n+1) T) := by
    intro T
    have hm := mul_nonneg (by positivity : 0 ≤ 4*v) (Detect.mass_nonneg D hρ p T)
    by_cases hz : χ T = 0
    · exact Eventually.of_forall fun _ => by simp only [hz,zero_mul,zero_sub]; exact neg_nonpos.mpr hm
    obtain ⟨c,hc⟩ := hs.real T hz
    filter_upwards [profit D q hb hc hL ha hK hw hρ hδ (hs.long T hz) hv hv'] with n hn
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (hs.low T))
    rw [mul_sub,mul_assoc (χ T)]
    exact sub_le_sub_left (mul_le_of_le_one_left hm (hs.high T)) _

theorem mass_total (p : α) (hρ : Distribution ρ) :
    total (fun T a => twins (circuit D (J T) a) T p (netCharge ρ)) ≤ 1 := by
  rw [on_two D J p (fun _ _ => netCharge ρ) (fun _ _ _ _ => rfl)]
  exact Weighted.eval_upper _ (fair ι).total fun _ _ => mass_others hρ _ p

def proceeds (ρ : α → ℝ) (p : α) (δ z K w v L : ℝ) (T : Finset α) (a : Toss ι) :=
  let E := circuit D (J T) a
  selected E p ρ δ T * Detect.gain E q ρ p z K w v L T

theorem reply_lower (hb : D.Built) (hr : Rule D J) (p : α)
    (hL : 0 < L) (ha : 0 < z) (hK : 0 < K) (hw : 0 < w)
    (hρ : Distribution ρ) (hδ : 0 < δ) (hv : 0 < v) (hv' : v ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (fair ι).law.eval (fun c => proceeds D q J ρ p δ z K w v L (loop (D.run c) p) c) - 4*v ≤
      reply D q J ρ p δ L (n+1) := by
  have he (T : Finset α) (a : Toss ι) :=
    gain_one (circuit D (J T) a) q (circuit_built D hb _ _) (selection _ ρ p hδ)
      hL ha hK hw hρ hδ hv hv' T
  filter_upwards [eventually_all.mpr (fun T => eventually_all.mpr (he T))] with n hn
  rw [reply_eq D q J hb hr ρ p hδ]
  have hg : ∀ T x y, Apart (J T) x y →
      proceeds D q J ρ p δ z K w v L T x = proceeds D q J ρ p δ z K w v L T y := by
    intro T x y h
    simp only [proceeds,circuit_free D h]
  apply le_trans _ (total_le hn)
  rw [total_sub,total_mul (4*v),← on_one D J p _ hg]
  exact sub_le_sub (le_of_eq rfl) (mul_le_of_le_one_right (by positivity) (mass_total D J p hρ))

end Mott.Wind.Mobile
