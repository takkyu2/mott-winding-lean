module

public import Winding.StarFit
public import Winding.PlotRate
public import Winding.ChainBound

/-! # Transferring the enlarged tests along chains of overlapping charts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Star
open Plots (Tame tame_rate)
set_option synthInstance.maxSize 512

open BoxGrid Chime
open scoped Fin.NatCast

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

variable {Fs : ℕ → Atlas ι p N M H} {As : ℕ → Point → Prop} {j : ℕ}
  {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}



def secured (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (z : Port p N M) (c : Toss ι) :=
  Tame ℓ (test F ℓ (ℓ.useful A) {z} c)

theorem root_tame (h : Climb ℓ g u Z₀ L) (e : FineRate ℓ.b ε)
    (hs : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε) (z : Port p N M) :
    conditioned F ℓ A ε z (secured F ℓ A z) ((1/8:ℝ)^ℓ.capacity) := by
  intro U V f hu
  have hp := sparse_avoid hs hc hu (Subset.refl _) posts_on
  have he : (1:ℝ) ≤ 2*(L:ℝ)^3 := by
    have hi := one_le_pow₀ h.origin (n := 3)
    linarith
  refine le_trans ?_ (tame_rate h e he (rare hs hc hp (spatial h.radix)))
  apply Weighted.event_mono
  rintro c _ ⟨hn,hp⟩
  exact fun hh => hn (Tame.mono hh (fun _ h' => on_root hp h'))


def verifiedRoot (F : ℕ → Atlas ι p N M H) (ℓ : Layout H) (A : ℕ → Point → Prop)
    (z : Port p N M) (j : ℕ) (c : Toss ι) :=
  ∀ a ≤ j, secured (F a) ℓ (A a) z c


def consecutive (Fs : ℕ → Atlas ι p N M H) (ℓ : Layout H) (As : ℕ → Point → Prop)
    (z : Port p N M) (a j : ℕ) (c : Toss ι) :=
  ∀ b, a ≤ b → b ≤ j → secured (Fs b) ℓ (As b) z c

theorem density_relay (h : Climb ℓ g u Z₀ L) (d₀ : Chain Fs ℓ As j C S t m rates loss copies ζ)
    (z : Port p N M) {a : ℕ} (ha : a ≤ j) :
    ∃ D₀ : Toss ι → Prop, conditioned (Fs a) ℓ (As a) (rates a) z D₀ ((1/4:ℝ)^ℓ.capacity) ∧
      (fair ι).law.event (fun c => D₀ c ∧ ¬consecutive Fs ℓ As z a j c) ≤
        ((j-a:ℕ):ℝ)*(1/2)^ℓ.capacity := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨secured (Fs j) ℓ (As j) z,(root_tame h (d₀.fine j le_rfl)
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
    have h₁ := root_tame h (d₀.fine a ha.le) hs hp z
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


variable [NeZero p] [NeZero L] {μ : Occ (Site L) p} {σ : Toss ι → Wiring p}

theorem density_seed (h : Climb ℓ g u Z₀ L) (d₀ : Chain Fs ℓ As j C S t m rates loss copies ζ)
    (hr : (Fs 0).Realization ℓ (As 0) μ σ C S (rates 0)) (hw : 4*m ≤ 2^(8*u))
    (α : Fin p) (E : Toss ι → Prop) :
    (fair ι).law.eval (fun c => if E c then oneBox ζ (ℓ.area L (212*u)) α (μ,σ c) else 0) ≤
      (fair ι).law.event (fun c => verifiedRoot Fs ℓ As (rootPort N M α) j c ∧ E c) +
        2*lacks ℓ (212*u) (Wind.fine u) (As 0) + ((j:ℝ)+2)/Z₀ := by
  let r := rootPort N M α
  obtain ⟨D₀,hd,he⟩ := density_relay h d₀ r (Nat.zero_le _)
  have hi := first_patch E h hr (d₀.quota 0 (Nat.zero_le _)) hw hd
  have hh := (fair ι).law.event_or (fun c => verifiedRoot Fs ℓ As r j c ∧ E c)
    (fun c => D₀ c ∧ ¬consecutive Fs ℓ As r 0 j c)
  have hm : (fair ι).law.event (fun c => D₀ c ∧ E c) ≤ _ := le_trans (Weighted.event_mono _ (fun c _ hc => by
    by_cases hw : verifiedRoot Fs ℓ As r j c
    · exact Or.inl ⟨hw,hc.2⟩
    exact Or.inr ⟨hc.1,fun h' => hw (fun b hb => h' b (Nat.zero_le b) hb)⟩)) hh
  rw [Nat.sub_zero] at he
  have ht := he.trans (mul_le_mul_of_nonneg_left (small_cap h) (Nat.cast_nonneg _))
  rw [add_div,show 2/(Z₀:ℝ) = 2*(1/(Z₀:ℝ)) by ring,show (j:ℝ)/Z₀ = j*(1/(Z₀:ℝ)) by ring]
  unfold r at *
  linarith only [hi,hm,ht]

end Mott.Wind.Star
