module

public import Mott.ProjectedMesh

/-! # Continuous time at each integer side length, followed by the thermodynamic limit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ}

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
open Filter

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
variable {s c D q : ℝ} {Q V : ℕ}

/-- Numerical requirements at a single volume, with no microscopic step count. -/
structure Extent (H N M R b k₀ j C S Q V L : ℕ) (θ ε q r c D : ℝ) where
  layout : Layout H
  garden : Garden H L
  zone : layout.zoned L
  tests : Outlook layout M R b k₀ j V θ q ε
  clock : (M+1)*(N+1) = Q*b
  sheet : Sheet layout N M R b k₀ j C S θ ε
  costs : Costs layout M C S ε
  bounds : Measurements layout N M (L^3) r (D*(L:ℝ)^2) c ε

namespace Extent
variable (T : Timing s r q V Q b d m w)
  (W : Extent H N M R b k₀ j C S Q V L θ ε q r c (penaltySize m (beta s r)))
include T W

theorem finite (hL : 3 ≤ L) (hv : largeEnough m (beta s r) (rootVol L))
    (hn : 2048 ≤ n+1) (hm : m ≤ n) (ht : w / ((n+1:ℕ):ℝ) ≤ W.bounds.u) :
    (gainFraction H M c)^2 ≤
      pairTrace (cubicMesh L (m+1) (n+1) r 0 w) / symTrace (cubicMesh L (m+1) (n+1) r 0 w) +
      1 / ((L^3:ℕ):ℝ) := by
  let : NeZero L := ⟨by omega⟩
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) W.garden.side).ne'⟩
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  obtain ⟨h,P,hP⟩ := T.mesh.project hL hv n
  have hd := mul_nonneg (penaltySize_pos m (beta s r)).le (sq_nonneg (L:ℝ))
  let B := Panel.actual P le_rfl hP hd T hk hL hn hm W.garden W.zone W.tests
    W.clock W.sheet W.costs
  have he := W.bounds.finite P B hL ht
  rw [P.center_pair] at he
  exact he

theorem continuous (hL : 3 ≤ L) (hv : largeEnough m (beta s r) (rootVol L)) :
    (gainFraction H M c)^2 ≤ P₂ L r (beta s r) + 1 / ((L^3:ℕ):ℝ) := by
  rw [T.mesh.length]
  refine mesh_pair_lower (h := 0) hL T.mesh.pos.le
    (show 0 ≤ w by linarith only [T.mesh.lower]) ?_
  filter_upwards [eventually_ge_atTop (2048:ℕ),eventually_ge_atTop (m+1),
    step_small w W.bounds.insert.time] with n hn hm ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact W.finite T hL hv hn (by omega) ht

omit W in
theorem infinite (hh : 0 < H) (hc : 0 < c)
    (he : ∀ᶠ L : ℕ in atTop, Nonempty
      (Extent H N M R b k₀ j C S Q V L θ ε q r c (penaltySize m (beta s r)))) :
    0 < liminf (fun L : ℕ => P₂ L r (beta s r)) atTop := by
  have hw : 0 ≤ w := le_trans (by norm_num) T.mesh.lower
  have hβ : 0 ≤ beta s r := by rw [T.mesh.length]; positivity
  refine positive_pair_limit T.mesh.pos.le hβ (gainFraction_pos hh M hc) ?_
  filter_upwards [he,eventually_ge_atTop (3:ℕ),large_eventually m (beta s r)]
    with L h hL hv
  exact h.some.continuous T hL hv

end Extent
end Mott
