module

public import Mott.ScaleValues

/-! # Parameters independent of the volume and their transfer to a full-depth layout -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}


open Filter
open BoxGrid
namespace Atlas

variable {b g u z H N M : ℕ} {σ : ℝ} {ℓ : Layout H}
variable {q D ε r : ℝ}
variable {R C S d k₀ j V Q : ℕ} {θ : ℝ}

def Layout.resize (ℓ : Layout H) {n d : ℕ} (he : n ≤ d) : Layout H where
  b := ℓ.b
  d := d
  h := ℓ.h
  n := n
  B := ℓ.B
  K := ℓ.K
  a := ℓ.a
  σ := ℓ.σ
  o := fun _ => 2
  side := ℓ.side
  scale := ℓ.scale
  growth := ℓ.growth
  height := he
  positive := ℓ.positive
  speed := ℓ.speed
  room := ℓ.room
  gap := ℓ.gap

structure Base (ℓ : Layout H) (g M C S : ℕ) (ε : ℝ) : Prop where
  radix : Radix ℓ.b g ℓ.σ
  pad : 33*ℓ.B ≤ H
  grant : 0 < ε
  tiny : ε ≤ 1/1024
  tests : (ℓ.b:ℝ)^6*ε ≤ 1/2
  crowded : options M H ℓ.B ℓ.K * ε^ℓ.K ≤ ε^32768
  rows : RangeOK ℓ C S M
  duration : 0 < S
  price : 2*(ℓ.cost*ℓ.K) ≤ S*(ε^5)^2

theorem Sheet.resize (hs : Sheet ℓ N M R b k₀ j C S θ ε) (he : n ≤ d) :
    Sheet (ℓ.resize he) N M R b k₀ j C S θ ε :=
  ⟨hs.plan,hs.speed,hs.starts,hs.buffer,hs.width,hs.enough,hs.divides,hs.risk,hs.escape⟩

theorem outlook_resize (ho : Outlook ℓ M R b k₀ j V θ q ε) (he : n ≤ d) :
    Outlook (ℓ.resize he) M R b k₀ j V θ q ε :=
  ⟨ho.many,ho.edges,ho.space,ho.regime,ho.tests,ho.nonneg,ho.apart,ho.rare⟩

theorem ClimbExtra.resize (e : ClimbExtra ℓ N M z D ε r) (he : n ≤ d) :
    ClimbExtra (ℓ.resize he) N M z D ε r :=
  ⟨e.fee,e.cost,e.rows,e.slots,e.travel,e.rate,e.bound,e.back,e.grant,e.tiny,
    e.tests,e.tail,e.weight,e.hops⟩

theorem pow_unbounded (hb : 1 < b) : Tendsto (fun u : ℕ => b^u) atTop atTop :=
  tendsto_atTop_mono (fun u => (below_binary u).trans (Nat.pow_le_pow_left hb _)) tendsto_id

theorem cast_unbounded (hb : 1 < b) : Tendsto (fun u : ℕ => (↑(b^u:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (pow_unbounded hb)

namespace Base
variable (h : Base ℓ g M C S ε)
include h

theorem costs (he : n ≤ d) (h' : Climb (ℓ.resize he) g u z L)
    (e : ClimbExtra ℓ N M z D ε r) :
    Costs (ℓ.resize he) M C S ε :=
  ⟨h.grant,h.tiny.trans (by norm_num),h.radix.spatial,h.tests.trans (by norm_num),
    h.crowded,⟨h.rows.short,h.rows.inside⟩,h.duration,h.price,h'.tall (e.resize he)⟩

theorem extra (N : ℕ) (hd : 0 < D) (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ u : ℕ in atTop, ClimbExtra ℓ N M (ℓ.b^u) D ε r := by
  have hb := h.radix.base
  have he := pow_unbounded hb
  have ht := cast_unbounded hb
  filter_upwards [ht.eventually (eventually_ge_atTop D),he.eventually (eventually_ge_atTop (N+1)),
    he.eventually (eventually_ge_atTop (M+1)),ht.eventually (eventually_ge_atTop ℓ.cost),
    ht.eventually (eventually_ge_atTop (1/r)),ht.eventually (eventually_ge_atTop (1/ε^15)),
    ht.eventually (eventually_ge_atTop (Real.exp 6)),ht.eventually (eventually_ge_atTop (hopCost+1))]
    with u hD hN hM hc h₁ h₂ hw hh
  have := ℓ.base_pos
  have := h.grant
  exact ⟨hd,hD,hN,hM,hc,hr,hr',(div_le_comm₀ (by positivity) hr).mpr h₁,
    h.grant,h.tiny,h.tests,(div_le_comm₀ (by positivity) (by positivity)).mpr h₂,hw,hh⟩

end Base
end Atlas
end Mott
