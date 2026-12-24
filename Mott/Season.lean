module

public import Mott.DarkRisk

/-! # The same spatial tree can serve all cuts of a given sample -/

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

variable [Fintype ι]


def works (F : Atlas ι p N M H) (ℓ : Layout H) (X : Point) (c : Toss ι) :=
  ∀ i, Working (F.time X) (F.pick X) (scanRow i) (tolerance ℓ.K) ℓ.a c

omit [Fintype ι] in
theorem works_local (F : Atlas ι p N M H) (ℓ : Layout H) (X : Point) :
    Localized (F.pick X).sees (fun c => ¬ F.works ℓ X c) := by
  intro c y he hn hh
  apply hn
  intro i
  exact by_contra fun h' => not_working_local (F.time X) (F.pick X) (scanRow i)
    (tolerance ℓ.K) ℓ.a c y he h' (hh i)

theorem works_event (F : Atlas ι p N M H) {θ : ℝ}
    (h : ∀ i, risk (tolerance ℓ.K) ℓ.a (F.time X ∘ scanRow i) ≤ θ) :
    (fair ι).law.event (fun c => ¬ F.works ℓ X c) ≤ (M+1:ℝ)*θ := by
  let e := fun i c => ¬ Working (F.time X) (F.pick X) (scanRow i) (tolerance ℓ.K) ℓ.a c
  refine ((fair ι).law.event_union univ e (fun c _ hc => by
    obtain ⟨i,hi⟩ := not_forall.mp hc; exact ⟨i,mem_univ _,hi⟩)).trans ?_
  refine (sum_le_sum (fun i _ => (not_working _ _ _ _ _).trans (h i))).trans_eq ?_
  simp

structure Season (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (C S : ℕ) (ε : ℝ) : Prop where
  sound : ∀ X, A X → F.Sound ℓ.B X
  disjoint : ∀ X, A X → ∀ Z, A Z → ¬Near 7 X Z →
    ∀ j, (F.pick X).sees j → ¬(F.pick Z).sees j
  forward : ∀ X, A X → (fair ι).law.event (fun c => ¬ F.works ℓ X c) ≤ ε^32768
  backward : ∀ z, F.Listed z → A (F.box z) →
    (fair ι).law.event (fun c => ¬ F.reached ℓ C S z c) ≤ ε^6

structure Costs (ℓ : Layout H) (M C S : ℕ) (ε : ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1/8
  spatial : 8 ≤ ℓ.σ^2
  forks : (ℓ.b:ℝ)^6*ε ≤ 1
  crowded : options M H ℓ.B ℓ.K * ε^ℓ.K ≤ ε^32768
  rows : RangeOK ℓ C S M
  duration : 0 < S
  price : 2*(ℓ.cost*ℓ.K) ≤ S*(ε^5)^2
  tall : upperLoss ℓ.b ℓ.d ℓ.n 1 (ε^15) ≤ ε^15

def rowTest (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) (c : Toss ι) (X : Point) :=
  A X → F.works ℓ X c

def fitTest (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (X : Point) :=
  A X → ∀ i, F.FitRow ℓ.B ℓ.K ℓ.a P c i X

namespace Season
variable (h : F.Season ℓ A C S ε)
include h

theorem forward_joint (he : 0 < ε) (hs : Separated V) :
    (fair ι).law.event (misses (F.rowTest ℓ A) V) ≤ (ε^32768)^V.card := by
  by_cases hx : ∀ X ∈ V, A X
  swap
  · rw [event_none (fun c h' => hx fun X hX =>
      by_contra fun hn => h' X hX fun h₀ => (hn h₀).elim)]
    positivity
  refine le_trans ?_ ((fair ι).independent_upper
    (S := fun X => (F.pick X).sees) (A := fun X c => ¬ F.works ℓ X c) (I := V)
    (fun X _ => works_local _ _ _) (fun X hX Z hZ hn =>
      h.disjoint _ (hx _ hX) _ (hx _ hZ) (hs _ hX _ hZ hn))
    (fun X hX => h.forward _ (hx _ hX)))
  exact Weighted.event_mono _ fun c _ he X hX hf => he X hX fun _ => hf

theorem rare (h₀ : Costs ℓ M C S ε) (hp : F.Avoid ℓ A ε P) :
    Rare ℓ.b ℓ.n 1 (fair ι).law (F.fitTest ℓ A P) 1 (ε^15) := by
  have hs := h₀.small
  apply rare_of_separated ℓ.base_pos zero_le_one h₀.positive (by linarith) h₀.forks
  intro V hv hf
  rw [one_mul]
  exact two_causes h₀.positive (by linarith)
    (fun _ hu => h.forward_joint h₀.positive (hf.mono hu))
    (fun _ hu => dark_joint hp h₀.positive h₀.spatial h.sound h₀.crowded
      (hv.mono hu) (hf.mono hu))
    (fun _ _ _ _ hw hd hA i => ⟨h.sound _ hA,hd hA i,hw hA i⟩)

end Season
end Atlas
end Mott
