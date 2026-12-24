module

public import Mott.Detour
public import Mott.Pull

/-! # The full schedule test uses only ordered subarrays of distinct trials -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}

open Chime
variable {τ : Type} {J R k₀ b a j : ℕ} {θ q : ℝ} {P : PM (Chime L)}


def realized (x : Fin n → Chime L) (y : Toss (Fin n)) : List (Ringing L) :=
  List.ofFn fun i => (x i,y i)

theorem realized_marks (x : Fin n → Chime L) (y : Toss (Fin n)) :
    (realized x y).map Prod.fst = List.ofFn x := by rw [realized,List.map_ofFn]; rfl

def risk (k a : ℕ) (x : Fin n → Chime L) : ℝ :=
  (fair (Fin n)).law.event fun y => ¬Every L k a (1024*a) (realized x y)

theorem risk_mean (P : PM (Chime L)) (k a n : ℕ) :
    (P.rows (Fin n)).law.eval (risk k a) =
    ((ringing P).words n).event (fun w => ¬Every L k a (1024*a) w) := by
  rw [Weighted.event_flag,PM.words_eval]
  exact P.row_pair bit (ringing P) (fun c b => by simp [ringing,bit,div_eq_mul_inv])
    (fun x : Fin n → Ringing L => flag (¬Every L k a (1024*a) (List.ofFn x)))

/-- Forward trial indices within an interval, and indices inspected before its start. -/
structure Programme (τ : Type) (J R b k₀ j : ℕ) where
  forward : Fin J → Fin (R*b) ↪ τ
  reverse : Fin J → Fin (horizon k₀ j*b) ↪ τ

namespace Programme
variable (G : Programme τ J R b k₀ j)

def marks (x : τ → Chime L) (i : Fin J) := x ∘ G.forward i

def before (x : τ → Chime L) (i : Fin J) := List.ofFn (x ∘ G.reverse i)

structure Test (k a : ℕ) (θ : ℝ) (x : τ → Chime L) : Prop where
  pace : ∀ i, Slow (List.ofFn (G.marks x i)) (256*R)
  chance : ∀ i, risk k a (G.marks x i) ≤ θ
  compass : ∀ i, staged b k₀ j (G.before x i)

/-- A union bound, with a loss of 1/θ only for actual-trajectory failures. -/
def error (L J R k₀ j k a : ℕ) (θ : ℝ) :=
  J * (((L^3:ℕ):ℝ)*Real.exp (-(R:ℝ)) +
    ((L^3:ℕ):ℝ)^k * (1/2:ℝ)^a / θ +
    j * (9*((L^3:ℕ):ℝ)*Real.exp (1/4 - k₀/64)))

structure Regime (L R k₀ j k a : ℕ) (θ : ℝ) : Prop where
  watch : 2^48 ≤ a
  few : 48*k^2 ≤ a
  time : a^10 ≤ R
  large : 16384*a^2 ≤ L
  seen : 7*((L^3:ℕ):ℝ) * Real.exp (-(a:ℝ)/32) ≤ 1/4
  base : 0 < k₀
  wide : 2^24 * budget k₀ j < L
  tolerated : 0 < θ

variable [Fintype τ] [DecidableEq τ]

theorem risk_bound [NeZero L] (ht : Pace b ρ) (hp : Full P ρ) (hb : 16 ≤ b)
    (H : Regime L R k₀ j k a θ) (i : Fin J) :
    (P.rows τ).law.event (fun x => ¬risk k a (G.marks x i) ≤ θ) ≤
      ((L^3:ℕ):ℝ)^k * (1/2:ℝ)^a / θ := by
  rw [le_div_iff₀ H.tolerated,mul_comm]
  refine ((P.rows τ).law.markov (f := fun x => risk k a (G.marks x i))
    (fun _ _ => Weighted.event_nonneg _ _) (fun _ _ h => (not_le.mp h).le)).trans ?_
  unfold marks
  rw [P.pull (G.forward i) (risk k a),risk_mean]
  exact watch ht hp hb H.watch H.few H.large H.seen (Nat.mul_le_mul_right _ H.time)

theorem test_bound [NeZero L] (ht : Pace b ρ) (hp : Full P ρ) (hb : 16 ≤ b)
    (H : Regime L R k₀ j k a θ) :
    (P.rows τ).law.event (fun x => ¬G.Test k a θ x) ≤ error L J R k₀ j k a θ := by
  let A := fun i (x : τ → Chime L) => ¬Slow (List.ofFn (G.marks x i)) (256*R)
  let B := fun i (x : τ → Chime L) => ¬risk k a (G.marks x i) ≤ θ
  let C := fun i (x : τ → Chime L) => ¬staged b k₀ j (G.before x i)
  let D := fun i x => (A i x ∨ B i x) ∨ C i x
  refine ((P.rows τ).law.event_union univ D ?_).trans ?_
  · intro x _ hx
    by_contra! hn
    have hh (i) : ¬D i x := hn i (mem_univ _)
    exact hx ⟨fun i => Classical.byContradiction fun f => hh i (.inl (.inl f)),
      fun i => Classical.byContradiction fun f => hh i (.inl (.inr f)),fun i => Classical.byContradiction fun f => hh i (.inr f)⟩
  unfold error
  conv_rhs => rw [← Fintype.card_fin J,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  refine ((P.rows τ).law.event_or (fun x => A i x ∨ B i x) (C i)).trans (add_le_add
    (((P.rows τ).law.event_or (A i) (B i)).trans (add_le_add ?_ (G.risk_bound ht hp hb H i))) ?_)
  · unfold A marks
    rw [Weighted.event_flag,P.row_word (G.forward i) (fun w => flag (¬Slow w (256*R)))]
    exact slow_prob ht (fun e => (hp e).le) R
  unfold C before
  rw [Weighted.event_flag,P.row_word (G.reverse i) (fun w => flag (¬staged b k₀ j w))]
  exact compass_bound ht hp hb H.base H.wide

end Programme
end Mott
