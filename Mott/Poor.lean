module

public import Mott.Representative

/-! # Low density in a small cube forces either a failed test or many short arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} [Fintype ι] [NeZero L] [NeZero p]
  {ε : ℝ} {C : ℕ} {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {s : Site L}
variable {l t j : ℕ}

namespace Realization
variable (h : F.Realization ℓ A u σ C S ε)
include h
variable {Z : ℝ}

theorem participation (hx : ℓ.held A k X) (hr : ready ℓ.b (F.responds ℓ A c) k X)
    (hk : k ≤ ℓ.d) (t : ℕ) :
    let W := boxLaw L (ℓ.sideAt k) X
    1 ≤ (H:ℝ)^3*2^k * (Tip.density (u,σ c) t W + W.eval (F.toll ℓ A u t c)) := by
  let g := fun s => Tip.member (u,σ c) t s + F.toll ℓ A u t c s
  have hn (s) : 0 ≤ g s := add_nonneg (flag_nonneg _) (F.toll_nonneg _ _ _ _ _ _)
  have hu : meet (ℓ.held A) (ready ℓ.b (F.responds ℓ A c)) k X := ⟨hx,hr⟩
  have hl : Layered ℓ.b ℓ.d (meet (ℓ.held A) (ready ℓ.b (F.responds ℓ A c))) :=
    layer_pair ℓ.base_pos _ _ _ _
  have ha (Y) (hy : meet (ℓ.held A) (ready ℓ.b (F.responds ℓ A c)) 0 Y) :
      1 ≤ ∑ y ∈ tiles H Y, g (wrap L y) :=
    (h.read (spine_zero.mp hy.1) (ready_zero.mp hy.2) t).trans
      (single_le_sum (fun _ _ => hn _) (show ℓ.selected Y ∈ tiles H Y from child_tiles _ _))
  have hh := hl.population ℓ.scale.wide ℓ.width (fun y => hn (wrap L y)) ha hk hu
  dsimp only [Tip.density]
  rw [← Weighted.eval_add,boxLaw_eval,← mul_div_assoc,
    le_div_iff₀ (by have := ℓ.side_pos k; positivity),one_mul]
  exact hh

theorem poor (hk : k ≤ ℓ.d) (hz : 0 < Z) (hl : 2*((H:ℝ)^3*2^k) ≤ Z)
    (X : Point) (t : ℕ) (c : Toss ι) :
    let W := boxLaw L (ℓ.sideAt k) X
    Tip.poor (u,σ c) t Z W ≤ flag (¬ℓ.held A k X) +
      flag (¬ready ℓ.b (F.responds ℓ A c) k X) + Z * W.eval (F.toll ℓ A u t c) := by
  let W := boxLaw L (ℓ.sideAt k) X
  have hn : 0 ≤ W.eval (F.toll ℓ A u t c) :=
    W.eval_nonneg fun _ _ => F.toll_nonneg _ _ _ _ _ _
  have hn' := mul_nonneg hz.le hn
  have hp : Tip.poor (u,σ c) t Z W ≤ 1 := (flag_unit _).2
  dsimp only
  by_cases hx : ℓ.held A k X
  swap
  · rw [flag_one hx]
    exact hp.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (flag_nonneg _)) hn')
  by_cases hr : ready ℓ.b (F.responds ℓ A c) k X
  swap
  · rw [flag_one hr]
    exact hp.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (flag_nonneg _)) hn')
  refine le_add_of_nonneg_of_le (add_nonneg (flag_nonneg _) (flag_nonneg _)) ?_
  by_cases he : Tip.density (u,σ c) t W < Z⁻¹
  swap
  · exact (flag_zero he).le.trans hn'
  have hh : 1 ≤ (H:ℝ)^3*2^k * (Tip.density (u,σ c) t W + W.eval (F.toll ℓ A u t c)) :=
    h.participation hx hr hk t
  have hc := mul_le_mul_of_nonneg_right hl
    (add_nonneg (Tip.density_pos (u,σ c) t W) hn)
  have ht := mul_lt_mul_of_pos_left he hz
  rw [mul_inv_cancel₀ hz.ne'] at ht
  refine hp.trans ?_
  change 1 ≤ Z * W.eval (F.toll ℓ A u t c)
  linarith only [hh,hc,ht]

theorem poor_mean (hk : k ≤ ℓ.n) (hz : 0 < Z) (hl : 2*((H:ℝ)^3*2^k) ≤ Z)
    (X : Point) (t : ℕ) :
    let W := boxLaw L (ℓ.sideAt k) X
    (fair ι).law.eval (fun c => Tip.poor (u,σ c) t Z W) ≤ flag (¬ℓ.held A k X) +
      ((ℓ.b:ℝ)^6*ε)^(2^k) + Z * (fair ι).law.eval (fun c => W.eval (F.toll ℓ A u t c)) := by
  have hh := h.signal.one hk X
  rw [Weighted.event_flag,one_mul] at hh
  refine ((fair ι).law.eval_mono fun c _ => h.poor (hk.trans ℓ.height) hz hl X t c).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ (fair ι).total]
  exact add_le_add_left (add_le_add_right hh _) _

end Realization
end Atlas
end Mott
