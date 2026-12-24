module

public import Winding.Relay

/-! # The same winding candidate in every chart -/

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

variable {Fs : ℕ → Atlas ι p N M H} {As : ℕ → Point → Prop} {j : ℕ}
  {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}


variable [NeZero p] [NeZero L] {μ : Occ (Site L) p} {σ : Toss ι → Wiring p}

theorem Chain.seed (h : Climb ℓ g u Z₀ L) (d₀ : Chain Fs ℓ As j C S t m rates loss copies ζ)
    (hr : (Fs 0).Realization ℓ (As 0) μ σ C S (rates 0)) (hw : 4*m ≤ 2^(8*u))
    (α : Fin p) (E : Toss ι → Prop) :
    (fair ι).law.eval (fun c => if E c then oneBox ζ (ℓ.area L (212*u)) α (μ,σ c) else 0) ≤
      (fair ι).law.event (fun c => working Fs ℓ As (rootPort N M α) j c ∧ E c) +
        2*lacks ℓ (212*u) (Wind.fine u) (As 0) + ((j:ℝ)+2)/Z₀ := by
  let r := rootPort N M α
  obtain ⟨D₀,hd,he⟩ := d₀.relay h r (Nat.zero_le _)
  have hi := first_patch E h hr (d₀.quota 0 (Nat.zero_le _)) hw hd
  have hh := (fair ι).law.event_or (fun c => working Fs ℓ As r j c ∧ E c)
    (fun c => D₀ c ∧ ¬leading Fs ℓ As r 0 j c)
  have hm : (fair ι).law.event (fun c => D₀ c ∧ E c) ≤ _ := le_trans (Weighted.event_mono _ (fun c _ hc => by
    by_cases hw : working Fs ℓ As r j c
    · exact Or.inl ⟨hw,hc.2⟩
    exact Or.inr ⟨hc.1,fun h' => hw (fun b hb => h' b (Nat.zero_le b) hb)⟩)) hh
  rw [Nat.sub_zero] at he
  have ht := he.trans (mul_le_mul_of_nonneg_left (small_cap h) (Nat.cast_nonneg _))
  rw [add_div,show 2/(Z₀:ℝ) = 2*(1/(Z₀:ℝ)) by ring,show (j:ℝ)/Z₀ = j*(1/(Z₀:ℝ)) by ring]
  unfold r at *
  linarith only [hi,hm,ht]

end Mott.Wind
