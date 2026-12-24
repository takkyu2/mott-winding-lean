module

public import Mott.PlotTree

/-! # Remote-exit bound for an arbitrary fixed pin set containing the large reservoir -/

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

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

variable {ε q δ : ℝ}

variable {V : Finset Point}

variable {z₀ : Port p N M}

variable {θ : ℝ}

variable [Fintype ι]


def Bad (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (P : Finset (Port p N M)) (k m : ℕ) (z : Port p N M) :=
  let T := F.fitTest ℓ (ℓ.useful A) P
  fun c => blown ℓ.b ℓ.d ℓ.n ℓ.o T c ∨ ¬ℓ.clear k m (T c) (F.loc z)

theorem remote_flow (hb : Bands ℓ k m) (hw : 8 ≤ ℓ.σ^2)
    (hL : ℓ.zoned L) (hf : F.Fence (ℓ.useful A) (inner L))
    (hn : F.largePins ℓ A ⊆ P) (ho : OnCuts P)
    (hz : z ∈ P) (he : z ∉ F.largePins ℓ A) (hx : ℓ.clear k m A (F.loc z))
    (hy : ¬Near (radius ℓ k m) (F.loc z) (F.loc v))
    (hp : 0 < (F.stream hz c).inflow v) (ht : ¬F.Bad ℓ A P k m z c) :
    m*((F.stream hz c).inflow v)^2 ≤ ℓ.cost*2 := by
  have hk := hb.height.trans ℓ.height
  have ha := Layout.held.occupied (hx.center) hk
  have h₁ : topClear ℓ.b ℓ.d ℓ.n ℓ.o (F.fitTest ℓ (ℓ.useful A) P c) :=
    by_contra (fun h => ht (.inl h))
  have h₂ : ℓ.clear k m (F.fitTest ℓ (ℓ.useful A) P c) (F.loc z) :=
    by_contra (fun h => ht (.inr h))
  have hg := pulse_ground hw ha (ho z hz) ho hn he h₁
  refine hg.radial (F.stream hz c) ?_ hf (fun X h => (useful_iff.mp h).1) hb
    (Layout.clear.inner hx hk hL) ?_ hy hp (stream_path hp)
  · intro X h
    exact (spine_zero.mp h).spine ℓ.base_pos
  exact fun y hy => spine.and (hx y hy) (h₂ y hy)

theorem Season.remote (h : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hb : Bands ℓ k m) (hL : ℓ.zoned L) (hf : F.Fence (ℓ.useful A) (inner L))
    (hn : F.largePins ℓ A ⊆ P) (ho : OnCuts P)
    (hz : z ∈ P) (hv : v ∈ P) (he : z ∉ F.largePins ℓ A)
    (hx : ℓ.clear k m A (F.loc z))
    (hy : ¬Near (radius ℓ k m) (F.loc z) (F.loc v))
    (hm : 0 < m) (hδ : 0 ≤ δ) (hq : ℓ.cost*2 ≤ m*δ^2) :
    (fair ι).law.event (fun c => nextPin (F.machine.run c) P z = v) ≤
      δ + ℓ.noise k m (ε^15) := by
  have ha := Layout.held.occupied (hx.center) (hb.height.trans ℓ.height)
  have hi := h.avoid hc ha.seed ((F.pins_sub ℓ A).trans hn) ho
  have ht := Layout.static_noise (h.rare hc hi) hc.small15 hb.height hx
  rw [F.stream_mean hz hv]
  refine le_trans ?_ (add_le_add_right ht δ)
  rw [← (fair ι).law.const_eval (fair ι).total δ,Weighted.event_flag,← Weighted.eval_add]
  refine Weighted.eval_mono _ fun c _ => ?_
  change _ ≤ δ + flag (F.Bad ℓ A P k m z c)
  by_cases he' : F.Bad ℓ A P k m z c
  · rw [flag_one he']
    exact ((F.stream hz c).in_unit v).2.trans (le_add_of_nonneg_left hδ)
  rw [flag_zero he',add_zero]
  by_contra! hh
  have hs := (remote_flow hb hc.spatial hL hf hn ho hz he hx hy (hδ.trans_lt hh) he').trans hq
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hh hδ (by decide : 2 ≠ 0))
    (Nat.cast_pos.mpr hm : 0 < (m:ℝ))).not_ge hs

end Atlas
end Mott
