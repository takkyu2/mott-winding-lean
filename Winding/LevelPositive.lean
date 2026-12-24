module

public import Winding.LevelEnergy

/-! # A uniform strictly positive response at fixed resistance and positive energy density -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}
open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {T : Finset α} {p : α} {c : Toss ι} (h : ι → ℝ) (q : α → ℝ)


def denominator (a K : ℝ) := 16*a + 192*K + 4
def factor (a K : ℝ) := 1/(4*denominator a K)
def small (a K : ℝ) := factor a K / 6

theorem denominator_lower (ha : 0 < a) (hK : 0 < K) : 4 ≤ denominator a K := by
  unfold denominator
  linarith

theorem factor_pos (ha : 0 < a) (hK : 0 < K) : 0 < factor a K := by
  unfold factor denominator
  positivity

theorem small_pos (ha : 0 < a) (hK : 0 < K) : 0 < small a K :=
  div_pos (factor_pos ha hK) (by norm_num)

theorem small_le (ha : 0 < a) (hK : 0 < K) : small a K ≤ 1 := by
  unfold small factor
  have he := denominator_lower ha hK
  have hp : 0 < denominator a K := by linarith
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
  linarith

theorem return_lower (ha : 0 < a) (hK : 0 < K) (hL : 0 < L) (hH : 0 < H) (hm : L ≤ a*H)
    (he : 0 ≤ e) :
    e * factor a K ≤
      e * H / 2 / price L (12*K*H) H - e * H / (L+H) * (6*small a K) := by
  have hd : 0 < denominator a K := by unfold denominator; positivity
  have hp := price_pos hL (by positivity : 0 ≤ 12*K*H) hH.le
  have hx : 2 * (e * factor a K) ≤ e*H/2 / price L (12*K*H) H := by
    rw [le_div_iff₀ hp]
    unfold factor
    field_simp
    have hh : price L (12*K*H) H ≤ H * denominator a K := by
      unfold price width denominator
      linarith
    linarith only [mul_le_mul_of_nonneg_left hh he]
  have hy : e*H/(L+H) ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL.le) he
  rw [small]
  linarith only [hx,mul_le_mul_of_nonneg_right hy (factor_pos ha hK).le]

theorem response_positive (hb : D.Built) (hc : loop (D.run c) p = univ)
    (hL : 0 < L) (hK : 0 < K) (ha : 0 < a) (hH : halfNorm D h univ = H) (hm : L ≤ a*H)
    (hk : ∀ x y, signed D univ h x ≠ 0 → signed D univ h y ≠ 0 →
       resistance D univ p x y ≤ K)
    (hx : x^2 ≤ (small a K)^2 * L) :
    ∀ᶠ n : ℕ in atTop, chance D univ p * factor a K ≤
      twins D univ p (fun B => signal L H x (flow D univ h B) n) := by
  have hp : 0 < H := pos_of_mul_pos_right (hL.trans_le hm) ha.le
  obtain ⟨m,hm'⟩ := eventually_atTop.mp (enough_levels hL (12*K*H))
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  cases n with
  | zero => omega
  | succ n =>
    exact (return_lower ha hK hL hp hm (chance_pos D hc).le).trans
      (response_energy D h hb hc hL hK hH hp hk (small_pos ha hK)
        (small_le ha hK) hx (hm' _ (by omega : m ≤ n)))

end Mott.Wind.Level
