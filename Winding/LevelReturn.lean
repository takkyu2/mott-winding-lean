module

public import Winding.LevelPayment

/-! # A strictly positive response with the cutoffs for short cycles -/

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


def tolerance (a K w : ℝ) := w * factor a K / chargeCost K

theorem tolerance_data (ha : 0 < a) (hK : 0 < K) (hw : 0 < w) (hw' : w ≤ 1) :
    0 < tolerance a K w ∧ tolerance a K w ≤ 1 := by
  have hk : 10 ≤ chargeCost K := by unfold chargeCost; linarith
  have hp : 0 < chargeCost K := by linarith
  have hf := factor_pos ha hK
  refine ⟨div_pos (mul_pos hw hf) hp, (div_le_iff₀ hp).mpr ?_⟩
  have h := small_le ha hK
  rw [small] at h
  linarith only [hk,h,mul_le_of_le_one_left hf.le hw']

theorem price_gain (ha : 0 < a) (hK : 0 < K) (hL : 0 < L)
    (hH : 0 < H) (hm : L ≤ a*H) (he : 0 ≤ e) :
    2 * (e * factor a K) ≤ e*H/2 / price L (12*K*H) H := by
  have hd : 0 < denominator a K := by unfold denominator; positivity
  have hp := price_pos hL (by positivity : 0 ≤ 12*K*H) hH.le
  rw [le_div_iff₀ hp]
  unfold factor
  field_simp
  have hh : price L (12*K*H) H ≤ H * denominator a K := by
    unfold price width denominator
    linarith
  linarith only [mul_le_mul_of_nonneg_left hh he]

theorem payment_positive (hb : D.Built) (hc : loop (D.run c) p = univ)
    (hL : 0 < L) (hK : 0 < K) (ha : 0 < a) (hH : halfNorm D h univ = H) (hm : L ≤ a*H)
    (hρ : Distribution ρ) (hw : 0 < w) (ht : w ≤ netCharge ρ univ)
    (hk : ∀ x y, signed D univ h x ≠ 0 → signed D univ h y ≠ 0 →
       resistance D univ p x y ≤ K)
    (hk' : ∀ x ∈ univ, ρ x ≠ 0 → resistance D univ p p x ≤ K)
    (δ : ℝ) (hx : x^2 ≤ tolerance a K w ^ 2*L) :
    ∀ᶠ n : ℕ in atTop, chance D univ p * (w * factor a K) ≤
      twins D univ p (payment D h ρ δ L H x n univ) := by
  have hp : 0 < H := pos_of_mul_pos_right (hL.trans_le hm) ha.le
  have he := chance_pos D hc
  have hg := price_gain ha hK hL hp hm he.le
  obtain ⟨hv,hv'⟩ := tolerance_data ha hK hw (ht.trans (hρ.le univ))
  have ht' := mul_le_mul ht hg (by have := factor_pos ha hK; positivity) (hρ.nonneg _)
  have hc' : 0 < chargeCost K := by unfold chargeCost; positivity
  have hq : chargeCost K * tolerance a K w = w * factor a K := by
    unfold tolerance
    field_simp
  obtain ⟨m,hm'⟩ := eventually_atTop.mp (enough_levels hL (12*K*H))
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  cases n with
  | zero => omega
  | succ n =>
    refine le_trans ?_ (payment_gain D h hb hc hL hK hH hp hρ hk hk' δ hv hv' hx
      (hm' n (by omega)))
    rw [hq]
    linarith only [ht']

end Mott.Wind.Level
