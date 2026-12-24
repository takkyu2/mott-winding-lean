module

public import Winding.StarRisk

/-! # A common reference for any safe comparison across a box boundary -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Star
set_option synthInstance.maxSize 512

open BoxGrid Atlas Chime
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S n g u L : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}
  {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {U V : Finset Point}
  {C : ℕ} {σ ε : ℝ}

variable {Ω : Type} {law : Weighted Ω} {check : Ω → Point → Prop}

theorem combine {Q R : Ω → Point → Prop}
    (he : 0 < ε) (hs : ε ≤ 1/2)
    (hq : ∀ V ⊆ U, law.event (misses Q V) ≤ (ε^16386)^V.card)
    (hr : ∀ V ⊆ U, law.event (misses R V) ≤ (ε^16386)^V.card)
    (hc : ∀ ω ∈ law.dom, ∀ X ∈ U, Q ω X → R ω X → check ω X) :
    law.event (misses check U) ≤ (ε^8192)^U.card := by
  let e := fun V ω => misses Q V ω ∧ misses R (U \ V) ω
  have h : law.event (misses check U) ≤ ∑ V ∈ U.powerset, law.event (e V) := by
    apply law.event_union _ e
    intro ω hω h'
    refine ⟨U.filter fun X => ¬Q ω X,mem_powerset.mpr (filter_subset _ _),
      fun _ hx => (mem_filter.mp hx).2,?_⟩
    intro X hx hr'
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    exact h' X hx (hc ω hω X hx (by_contra fun hn => hh (mem_filter.mpr ⟨hx,hn⟩)) hr')
  have ht (V) (hv : V ∈ U.powerset) : law.event (e V) ≤ (ε^8193)^U.card := by
    have hv' := mem_powerset.mp hv
    by_cases hl : U.card ≤ 2*V.card
    · refine le_trans (law.event_mono (B := misses Q V) (fun _ _ he => he.1))
        ((hq V hv').trans ?_)
      rw [← pow_mul,← pow_mul]
      exact pow_le_pow_of_le_one he.le (by linarith) (by omega)
    refine le_trans (law.event_mono (B := misses R (U \ V)) (fun _ _ he => he.2))
      ((hr _ sdiff_subset).trans ?_)
    rw [← pow_mul,← pow_mul,card_sdiff_of_subset hv']
    exact pow_le_pow_of_le_one he.le (by linarith) (by omega)
  refine h.trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 8193 = 1 + 8192 from rfl,pow_add,← mul_assoc]
  rw [pow_one]
  exact mul_le_of_le_one_left (by positivity) (by linarith)


def test (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (X : Point) :=
  F.fitTest ℓ A P c X ∧ night F ℓ A P c X

theorem on_root (h : belongs F z P c) (he : test F ℓ A P c X) : test F ℓ A {z} c X := by
  refine ⟨h.fit he.1,?_⟩
  intro Y hY hA i x
  refine (card_le_card ?_).trans (he.2 Y hY hA i x)
  intro y hy
  obtain ⟨hm,hn,hb⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hm,fun he => hn (h.absorb he),hb⟩

variable [Fintype ι]

theorem rare (hs : F.Season ℓ A C S ε) (hc : Costs ℓ M C S ε)
    (hp : F.Avoid ℓ A ε P) (hr : 216 ≤ ℓ.σ^2) :
    Rare ℓ.b ℓ.n 1 (fair ι).law (test F ℓ A P) 1 (ε^15) := by
  have he := hc.small
  apply rare_of_separated ℓ.base_pos zero_le_one hc.positive (by linarith) hc.forks
  intro V hv hf
  rw [one_mul]
  apply combine hc.positive (by linarith) (Q := F.rowTest ℓ A) (R := night F ℓ A P)
  · intro W hw
    refine (hs.forward_joint hc.positive (hf.mono hw)).trans ?_
    have hp := hc.positive
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_of_le_one hp.le (by linarith) (by decide)) _
  · exact fun _ hu => night_risk hs hc hp hr (hv.mono hu) (hf.mono hu)
  intro c _ X _ hw hd
  exact ⟨fun hA i => ⟨hs.sound _ hA,hd X (.refl _ _) hA i,hw hA i⟩,hd⟩

end Mott.Wind.Star
