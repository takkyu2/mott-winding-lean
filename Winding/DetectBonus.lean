module

public import Winding.DetectPayment

/-! # A uniform estimate even away from the profitable parents -/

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

def returnRate (a K w : ℝ) := 2*w * factor a K
def fine (a K w v : ℝ) := returnRate a K w + 10/v

theorem rate_pos (ha : 0 < a) (hK : 0 < K) (hw : 0 < w) : 0 < returnRate a K w :=
  mul_pos (by positivity) (factor_pos ha hK)

theorem fine_pos (ha : 0 < a) (hK : 0 < K) (hw : 0 < w) (hv : 0 < v) :
    0 < fine a K w v := add_pos (rate_pos ha hK hw) (by positivity)

def helpful (ρ : α → ℝ) (p : α) (T : Finset α) (a K w L H : ℝ) : Prop :=
  w ≤ netCharge ρ T ∧ L ≤ a * H ∧ exposure D p T h ≤ K * H

theorem neutral (hb : D.Built) (hc : loop (D.run c) p = T)
    (hL : 0 < L) (hH : halfNorm D h T = H) (hp : 0 ≤ H) (hρ : Distribution ρ)
    (δ x : ℝ) (hv : 0 < v) (hv' : v ≤ 1) (n : ℕ) (u : ℝ)
    (hu : u = 10/v ∨ (u = 10*v ∧ x^2 ≤ v^2*L)) :
    -u * chance D T p - 4*v*twins D T p (netCharge ρ) ≤
      twins D T p (payment D h ρ δ L H x n T) := by
  have h₀ : 0 ≤ u := by rcases hu with rfl|⟨rfl,_⟩ <;> positivity
  have he : twins D T p (fun _ => 0) = 0 := by simp [twins,Weighted.eval_const]
  refine le_trans ?_ (balance D h hb hc hL hH hp (F := fun _ => 0) (v := v) (ρ := ρ) h₀ ?_)
  · rw [he,zero_sub,neg_mul]
  intro B hs
  have ht := (mass_add (ρ := ρ) hs).le.trans (hρ.le T)
  rw [zero_sub,← neg_mul]
  rcases hu with rfl|⟨rfl,hx⟩
  · exact wide_share hL hp hv hv' (hρ.nonneg _) (hρ.nonneg _) ht δ n _ _
  exact narrow_share hL hp hv (hρ.nonneg _) (hρ.nonneg _) ht δ n hx _

theorem bonus_parent (hb : D.Built) (hc : loop (D.run c) p = T)
    (hL : 0 < L) (ha : 0 < a) (hK : 0 < K) (hH : halfNorm D h T = H)
    (hρ : Distribution ρ) (hg : helpful D h ρ p T a K w L H)
    (δ : ℝ) (hv : 0 < v) (hv' : v ≤ 1) (hx : x^2 ≤ v^2*L)
    (hn : width L (12*K*H) ≤ level L n) :
    (returnRate a K w - 10*v) * chance D T p - 4*v*twins D T p (netCharge ρ) ≤
      twins D T p (payment D h ρ δ L H x (n+1) T) := by
  obtain ⟨ht,hm,hk⟩ := hg
  have hp : 0 < H := pos_of_mul_pos_right (hL.trans_le hm) ha.le
  have he := chance_pos D hc
  have hh := price_gain ha hK hL hp hm he.le
  have ht' := mul_le_mul ht hh (by have := factor_pos ha hK; positivity) (hρ.nonneg _)
  refine le_trans ?_ (paid_gain D h hb hc hL hK hH hp hρ hk δ hv hv' hx hn)
  unfold returnRate
  linarith only [ht']

end Mott.Wind.Detect
