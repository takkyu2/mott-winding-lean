module

public import Mott.Harbor

/-! # A single injection without any backward inspection -/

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


def pulse (z : Port p N M) : Survey (Port p N M) := ⟨{z},N,0,fun _ _ => False⟩

theorem pulse_cut (hz : z.1.2 = 0) : OnCuts (pulse z).starts := by
  intro v hv
  rwa [show v = z from mem_singleton.mp hv]

theorem pulse_free {g : Perm (Port p N M)} : ¬(pulse z).locked g v := by
  rintro ⟨u,_,j,hj,hj',_⟩
  have hh : (pulse z).stops g u ≤ 0 := (pulse z).bound g u
  rw [Survey.length,Nat.eq_zero_of_le_zero hh,zero_mul] at hj'
  omega

theorem examine_pulse (F : Atlas ι p N M H) (ℓ : Layout H) (hz : z.1.2 = 0) :
    F.Inspects ℓ.B ℓ.K (pulse z) := by
  have hs := ℓ.speed; have hh := ℓ.gap
  refine ⟨rfl,Nat.succ_pos _,by change 0*ℓ.B+3 ≤ H; omega,pulse_cut hz,
    fun hu => (Nat.lt_irrefl 0 hu).elim,?_⟩
  intro X
  exact (card_filter_le _ _).trans ((card_singleton _).trans_le ℓ.positive)

theorem pulse_ground (hh : 8 ≤ ℓ.σ^2) (ha : ℓ.occupied A)
    (hz : z.1.2 = 0) (hp : OnCuts P) (hP : F.largePins ℓ A ⊆ P) (he : z ∉ F.largePins ℓ A)
    (ht : topClear ℓ.b ℓ.d ℓ.n ℓ.o (F.fitTest ℓ (ℓ.useful A) P c)) :
    F.Ground ℓ (pulse z) P c (F.forest ℓ A P c) := by
  obtain ⟨Z,hZ,hc,hs,hf⟩ := ha.reselect ht
  have hv : F.pins Z ⊆ F.largePins ℓ A := pin_mono hs
  refine ⟨examine_pulse F ℓ hz,?_,hp,ℓ.layer _ _,fun i _ h' => forest_fit h' i,Z,
    ?_,hf,by omega,hv.trans hP,disjoint_singleton_left.mpr (fun h => he (hv h))⟩
  · change 0*ℓ.B+8*ℓ.B ≤ H
    have := ℓ.gap; omega
  simpa only [Layout.light,Nat.cast_one] using hZ.sparse (d := ℓ.d) hh

variable [Fintype ι]

def stream (F : Atlas ι p N M H) (hz : z ∈ P) (c : Toss ι) :
    Current (pulse z) F.machine P c :=
  (pulse z).current F.clock.toBuilt (singleton_subset_iff.mpr hz) c

theorem stream_mean (F : Atlas ι p N M H) (hz : z ∈ P) (hv : v ∈ P) :
    (fair ι).law.event (fun c => nextPin (F.machine.run c) P z = v) =
      (fair ι).law.eval (fun c => (F.stream hz c).inflow v) := by
  let H := F.machine.expose P ((pulse z).asked F.machine)
  change _ = (fair ι).law.eval (fun c => ((fair ι).law.given H c).eval
    fun y => received (F.machine.run y) P {z} v)
  rw [Coins.tower,Weighted.event_flag]
  refine Weighted.eval_congr _ fun c _ => ?_
  rw [received_pin hv,mem_singleton,Equiv.symm_apply_eq]
  exact congrArg flag (propext eq_comm)

theorem stream_path {hz : z ∈ P} (h : 0 < (F.stream hz c).inflow v) :
    F.machine.High P (F.stream hz c).outflow ((F.stream hz c).inflow v) v z := by
  obtain ⟨w,hw,hh⟩ := ((pulse z).exposure F.clock.toBuilt P c).high (fair _)
    F.clock.toBuilt (T := {z}) (z := v) h
  rwa [mem_singleton.mp hw] at hh

end Atlas
end Mott
