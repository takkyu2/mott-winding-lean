module

public import Mott.Screening

/-! # Combining estimates conditional on a circuit with the physical history average -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ}

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero p]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
namespace Atlas
variable {Y : Weighted (Tip (Site L) p)} {D : ℝ}

structure Panel (ℓ : Layout H) (N M C S : ℕ) (ε D : ℝ) (Y : Weighted (Tip (Site L) p)) where
  zone : ℓ.zoned L
  costs : Costs ℓ M C S ε
  histories : Weighted (Point → Prop)
  mass : histories.total = 1
  fraction : ∀ k ≤ ℓ.n, histories.eval (fun A => ℓ.vacancy A k) ≤ ℓ.risk k D (ε^15)
  apply : ∀ (f : Tip (Site L) p → ℝ) (g : (Point → Prop) → ℝ),
    (∀ A, Applies ℓ N M C S ε f g A) → Y.eval f ≤ histories.eval g

namespace Panel

section
variable [NeZero (3*H)] [NeZero K] {Q V : ℕ} {s q : ℝ}

def actual (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hp : p ≤ K) (hv : P.Projected K D) (hd : 0 ≤ D)
    (T : Timing s r q V Q b d m w) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (hn : 2048 ≤ n+1) (hm : m ≤ n)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Costs ℓ M C S ε) : Panel ℓ N M C S ε D P.law where
  zone := hz
  costs := hc
  histories := (P.histories K).push
    (ℓ.outcome garden T.blocks.calendar hk hL (hs.plan.run (readout he)) θ)
  mass := (Weighted.push_total _ _).trans (P.histories_total hp)
  fraction k ha := by
    rw [Weighted.push_eval]
    exact P.fraction hp hv hd T hk hL hn hm garden hz hu _ hc ha
  apply f g ha := by
    rw [Weighted.push_eval]
    exact P.conditional T.blocks.calendar hk hL hp garden (T.blocks.ordered he) hs hz hc ha

end

variable (P : Panel ℓ N M C S ε D Y) {l t i : ℕ} {Z δ : ℝ}
include P

theorem scarce (hl : l ≤ ℓ.d) (t : ℕ) :
    scarcity (Y.paired (unif (ℓ.Index l))) t (ℓ.area L l) ≤
      ℓ.risk 0 D (ε^15) + ε + rush ℓ N M t / ℓ.space := by
  rw [scarcity,Weighted.paired_eval]
  refine (P.apply _ (fun A => ℓ.vacancy A 0 + ε + rush ℓ N M t / ℓ.space)
    (fun _ {_} _ _ {_} {_} {_} h => h.scarce t hl)).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.const_eval _ P.mass,
    Weighted.const_eval _ P.mass]
  exact add_le_add_left (add_le_add_left (P.fraction _ (Nat.zero_le _)) _) _

theorem poor (hl : l ≤ ℓ.d) (hk : k ≤ l) (hn : k ≤ ℓ.n)
    (hz : 0 < Z) (hu : 2*((H:ℝ)^3*2^k) ≤ Z)
    (v : ℓ.Offset l k) (t : ℕ) :
    (Y.paired (unif (ℓ.Index l))).eval (fun z => z.1.poor t Z (ℓ.small L l k v z.2)) ≤
      ℓ.factor l k * ℓ.risk k D (ε^15) + ((ℓ.b:ℝ)^6*ε)^(2^k) +
      Z * (ℓ.factor l k * (rush ℓ N M t / ℓ.space)) := by
  rw [Weighted.paired_eval]
  refine (P.apply _ (fun A => ℓ.factor l k * ℓ.vacancy A k + ((ℓ.b:ℝ)^6*ε)^(2^k) +
    Z * (ℓ.factor l k * (rush ℓ N M t / ℓ.space)))
    (fun _ {_} _ _ {_} {_} {_} h => h.poorly hl hk hn hz hu v t)).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ P.mass,
    Weighted.const_eval _ P.mass]
  exact add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (P.fraction k hn) (ℓ.factor_nonneg _ _)) _) _

theorem early (hl : l ≤ ℓ.d) (hk : k ≤ l) (hb : Bands ℓ i m)
    (hm : 0 < m) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ m*δ^2)
    (v w : ℓ.Offset l k) (t : ℕ) :
    (Y.paired (unif (ℓ.Index l))).eval (fun z =>
      z.1.early t (ℓ.small L l k v z.2) (ℓ.small L l k w z.2)) ≤
      δ + ℓ.noise i m (ε^15) + ℓ.bulk i m / (ℓ.sideAt k:ℝ)^3 +
      ℓ.factor l k * (ℓ.fringe i m + ℓ.bulk i m * ℓ.risk i D (ε^15)) +
      ℓ.factor l k * (rush ℓ N M t / ℓ.space) := by
  rw [Weighted.paired_eval]
  refine (P.apply _ (fun A =>
    δ + ℓ.noise i m (ε^15) + ℓ.bulk i m / (ℓ.sideAt k:ℝ)^3 +
    ℓ.factor l k * (ℓ.fringe i m + ℓ.bulk i m * ℓ.vacancy A i) +
    ℓ.factor l k * (rush ℓ N M t / ℓ.space))
    (fun _ {_} _ _ {_} {_} {_} h => h.early hb hm hd hq hl hk v w t)).trans ?_
  simp only [Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ P.mass]
  have hp := P.fraction i hb.height
  have hf := ℓ.factor_nonneg l k
  have hu : 0 ≤ ℓ.bulk i m := Nat.cast_nonneg _
  gcongr

end Panel
end Atlas
end Mott
