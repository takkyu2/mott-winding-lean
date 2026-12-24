module

public import Mott.Aim
public import Mott.Season
public import Mott.Back

/-! # Parameter requirements of the backward entrance test -/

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

variable {k₀ j : ℕ} {θ : ℝ}


structure Sheet (ℓ : Layout H) (N M R b k₀ j C S : ℕ) (θ ε : ℝ) : Prop where
  plan : Plan N M R b k₀ j
  speed : ℓ.B = 256*R
  starts : 0 < k₀
  buffer : 2*(S*ℓ.B+32*ℓ.B) ≤ k₀
  width : 4*(2^25*budget k₀ j) < H
  enough : horizon k₀ j*b ≤ C*(N+1)
  divides : N+1 ∣ k₀*b
  risk : (M+1:ℝ)*θ ≤ ε^32768
  escape : (63/64:ℝ)^j ≤ ε^6

theorem Sound.entry [Fintype ι] [NeZero (3*H)]
    (hs : F.Sound ℓ.B (F.box z)) (hz : F.Listed z)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hr : RangeOK ℓ C S M)
    (ht : Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (F.time (F.box z))) :
    (fair ι).law.event (fun c => ¬ F.reached ℓ C S z c) ≤ ε^6 := by
  obtain ⟨u,hp,_,he⟩ := hs.center hz rfl ℓ.width
  let D := 2^25*budget k₀ j
  have hd : 4*D < H := hu.width
  let T := F.goal ℓ.B S (F.box z)
  have hw (v) (hv : Inward u (aim u) (S*ℓ.B+32*ℓ.B) D v) :
      T (F.seats (F.box z) v) := by
    obtain ⟨hv',he'⟩ := aim_deep hs.pad hp hd hv
    unfold T goal
    rw [hs.read v (hv'.mono ℓ.width)]
    exact ⟨rfl,he'⟩
  have hv : C * (256*R)+2 ≤ H := by
    rw [← hu.speed]
    have := hr.initial; have := ℓ.speed; omega
  have hh := hs.view.enters T (i := z.1.1) hu.plan ht hu.enough
    (hp.mono hv) (aim u) hw hu.starts hu.buffer le_rfl (by omega) hu.divides
  rw [← he] at hh
  exact hh.trans hu.escape

end Atlas
end Mott
