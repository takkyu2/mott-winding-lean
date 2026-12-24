module

public import Mott.History
public import Mott.Vacancy

/-! # Canonical rarity and the distribution of accepted cubes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
open Calendar
variable {Q V : ℕ} {s q D : ℝ}
  {T : Timing s r q V Q b d m w}

structure Outlook (ℓ : Layout H) (M R b k₀ j V : ℕ) (θ q ε : ℝ) : Prop where
  many : 16 ≤ b
  edges : 12*(3*H)^3 ≤ b
  space : (3*H)^3 ≤ V
  regime : Programme.Regime (3*H) R k₀ j (tolerance ℓ.K) ℓ.a θ
  tests : Real.exp (2*q) *
    Programme.error (3*H) (M+1) R k₀ j (tolerance ℓ.K) ℓ.a θ ≤ 1/2
  nonneg : 0 ≤ q
  apart : 2*q ≤ H
  rare : Real.exp (2-q) ≤ ε^8192

def Atlas.Layout.outcome (ℓ : Layout H) (garden : Garden H L)
    (cal : Calendar (Fin Q × Fin b) m d) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (G : Programme (Fin Q × Fin b) (M+1) R b k₀ j) (θ : ℝ)
    (z : Film (Site L) K n m) :=
  ℓ.tested garden cal hk hL G θ (pieces (cubicGraph L) z)

namespace MeshLaw
variable (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
  (hp : p ≤ K) (hv : P.Projected K D) (hd : 0 ≤ D)
  (T : Timing s r q V Q b d m w) (hk : 2 ≤ K) (hL : 3 ≤ L)
  (hn : 2048 ≤ n+1) (hm : m ≤ n)
  (garden : Garden H L) (hz : ℓ.zoned L)
  (hu : Outlook ℓ M R b k₀ j V θ q ε)
  (G : Programme (Fin Q × Fin b) (M+1) R b k₀ j)
include hp hv hd hn hm hz hu

theorem separated {I : Finset Point} (hi : Separated I) :
    (P.histories K).event (misses (ℓ.outcome garden T.blocks.calendar hk hL G θ) I) ≤
      D*(ε^8192)^I.card := by
  by_cases he : I ⊆ ℓ.blocks
  swap
  · obtain ⟨X,hx,hx'⟩ := not_subset.mp he
    rw [event_none (fun z hh => hh X hx (fun h => (hx' h).elim))]
    exact mul_nonneg hd (pow_nonneg (by positivity) _)
  have hs : spaced H I (fun X => (garden.scene X).window) :=
    fun X hx Y hy hn => garden.scene_far (hz _ (he hx)) (hz _ (he hy)) (hi _ hx _ hy hn)
  have hh := T.clock_bound G hk hL P.offset hn hm hu.many hu.edges hu.regime hu.tests hs
    garden.side hu.nonneg hu.apart (fun X _ => (garden.scene X).size.trans hu.space)
    (fun X => (garden.scene X).lens)
  have hx := P.history_bound hp hv _ (Real.exp_pos _).le hh
  refine le_trans ((P.histories K).event_mono ?_) (hx.trans ?_)
  · intro z _ hf X hx ht
    exact hf X hx (fun _ => ht)
  rw [Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hu.rare _) hd

theorem rare (hc : Costs ℓ M C S ε) (a : ℕ) :
    Rare ℓ.b ℓ.n a (P.histories K)
      (ℓ.outcome garden T.blocks.calendar hk hL G θ) D (ε^15) :=
  rare_of_separated ℓ.base_pos hd hc.positive (hc.small.trans (by norm_num)) hc.forks
    fun _ _ hi => P.separated hp hv hd T hk hL hn hm garden hz hu G hi

theorem fraction (hc : Costs ℓ M C S ε) (ha : k ≤ ℓ.n) :
    (P.histories K).eval (fun z =>
      ℓ.vacancy (ℓ.outcome garden T.blocks.calendar hk hL G θ z) k) ≤
      ℓ.risk k D (ε^15) :=
  Layout.vacancy_mean (P.histories_total hp)
    (P.rare hp hv hd T hk hL hn hm garden hz hu G hc) hz hc.small15 ha

end MeshLaw
end Mott
