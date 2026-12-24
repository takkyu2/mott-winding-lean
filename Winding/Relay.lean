module

public import Winding.Checkpoints

/-! # Propagation through many charts without changing the conditional law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
open BoxGrid Chime
open scoped Fin.NatCast
set_option synthInstance.maxSize 512

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}

variable {V : Finset Point} {f : Point → Point}
variable [Fintype ι]

variable {L g u Z₀ m k t : ℕ} {ζ η ρ : ℝ} {α : Fin p}
  {D₀ : Toss ι → Prop}

variable {F' : Atlas ι p N M H} {A' : Point → Prop} {φ : Point → Point}


theorem Connect.give {ε' : ℝ} (h : Connect F F' ℓ A V f φ)
    (hd : Depot ℓ A' m η V f) (d₀ : Quota ℓ M t k m ε' ζ η)
    (hs : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hi : ((ℓ.B:ℝ)+1)*ε ≤ 2*η*(1/8)) (z : Port p N M) :
    conditioned F ℓ A ε z (supplied F' ℓ.B z V f η) ((1/8:ℝ)^ℓ.capacity) := by
  intro U W g hu
  have hp := sparse_avoid hs hc hu (Subset.refl _) posts_on
  have he := d₀.rate
  refine le_trans ?_ (few_faults (P := (fair ι).law)
    (G := unclaimed F' ℓ.B z f) (E := belongs F z (posts F ℓ.B U g)) ℓ.capacity
    (by positivity) (by linarith only [he,d₀.power_small]) hd.many ?_)
  · apply Weighted.event_mono
    rintro c _ ⟨hn,h'⟩
    rw [show (2:ℝ)*(2*η) = 4*η by ring]
    exact ⟨h',(not_le.mp hn).le⟩
  intro Q hq hsize
  have hh := hc.positive
  exact (h.missed hq hsize hs hc hp z).trans (pow_le_pow_left₀ (by positivity) hi _)

def working (F : ℕ → Atlas ι p N M H) (ℓ : Layout H) (A : ℕ → Point → Prop)
    (z : Port p N M) (j : ℕ) (c : Toss ι) :=
  ∀ a ≤ j, secure (F a) ℓ (A a) z c

variable {Fs : ℕ → Atlas ι p N M H} {As : ℕ → Point → Prop} {j : ℕ}
  {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}

structure Chain (Fs : ℕ → Atlas ι p N M H) (ℓ : Layout H) (As : ℕ → Point → Prop)
    (j C S t m : ℕ) (rates loss : ℕ → ℝ) (copies : ℕ → ℕ) (ζ : ℝ) : Prop where
  season : ∀ a ≤ j, (Fs a).Season ℓ (ℓ.useful (As a)) C S (rates a)
  costs : ∀ a ≤ j, Costs ℓ M C S (rates a)
  fine : ∀ a ≤ j, FineRate ℓ.b (rates a)
  quota : ∀ a ≤ j, Quota ℓ M t (copies a) m (rates a) ζ (loss a)
  pay : ∀ a < j, ((ℓ.B:ℝ)+1)*rates a ≤ 2*loss (a+1)*(1/8)
  connect : ∀ a < j, ∃ V f φ,
    Connect (Fs a) (Fs (a+1)) ℓ (As a) V f φ ∧ Depot ℓ (As (a+1)) m (loss (a+1)) V f

def leading (Fs : ℕ → Atlas ι p N M H) (ℓ : Layout H) (As : ℕ → Point → Prop)
    (z : Port p N M) (a j : ℕ) (c : Toss ι) :=
  ∀ b, a ≤ b → b ≤ j → secure (Fs b) ℓ (As b) z c

theorem Chain.relay (h : Climb ℓ g u Z₀ L) (d₀ : Chain Fs ℓ As j C S t m rates loss copies ζ)
    (z : Port p N M) {a : ℕ} (ha : a ≤ j) :
    ∃ D₀ : Toss ι → Prop, conditioned (Fs a) ℓ (As a) (rates a) z D₀ ((1/4:ℝ)^ℓ.capacity) ∧
      (fair ι).law.event (fun c => D₀ c ∧ ¬leading Fs ℓ As z a j c) ≤
        ((j-a:ℕ):ℝ)*(1/2)^ℓ.capacity := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨secure (Fs j) ℓ (As j) z,(root_secure h (d₀.fine j le_rfl)
      (d₀.season j le_rfl) (d₀.costs j le_rfl) z).mono
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _),?_⟩
    rw [event_none (fun c he => he.2 (fun b hb hb' => by rw [show b = j by omega]; exact he.1))]
    positivity
  | of_succ a ha ih =>
    obtain ⟨D,hD,hE⟩ := ih
    obtain ⟨V,f,φ,hc,hd⟩ := d₀.connect a ha
    have hs := d₀.season a ha.le
    have hp := d₀.costs a ha.le
    have ht := d₀.quota (a+1) ha
    have h₁ := root_secure h (d₀.fine a ha.le) hs hp z
    have h₂ := hc.give hd ht hs hp (d₀.pay a ha) z
    refine ⟨_,(h₁.both h₂).mono (trip_rate ℓ),?_⟩
    refine le_trans ?_ ((((fair ι).law.event_or _ _).trans
      (add_le_add (hd.release ht hD) hE)).trans_eq ?_)
    · apply Weighted.event_mono
      rintro c _ ⟨⟨hs',ht'⟩,hl⟩
      by_cases hn : D c
      · right
        refine ⟨hn,fun h' => hl ?_⟩
        intro b hab hbj
        rcases eq_or_lt_of_le hab with rfl|hh
        · exact hs'
        exact h' b hh hbj
      exact Or.inl ⟨hn,ht'⟩
    rw [show j-a = (j-(a+1))+1 by omega,Nat.cast_add,Nat.cast_one]
    ring

end Mott.Wind
