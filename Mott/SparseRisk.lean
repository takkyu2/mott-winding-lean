module

public import Mott.Coloring
public import Mott.Canopy

/-! # Combining separated estimates for two causes of failure -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {r j' t : ℕ} {X Y : Point} {V U W : Finset Point}

variable {ε θ D : ℝ} {P : Weighted Ω} {check : Ω → Point → Prop}


theorem rare_of_separated (hb : 0 < b) (hd : 0 ≤ D) (he : 0 < ε) (hs : ε ≤ 1)
    (ht : (b:ℝ)^6 * ε ≤ 1)
    (h : ∀ V, Spread b n r V → Separated V →
      P.event (misses check V) ≤ D * (ε^8192)^V.card) :
    Rare b n r P check D (ε^15) := by
  refine ⟨hb,hd,by positivity,?_⟩
  intro U hu
  obtain ⟨V,hv,hf,hk⟩ := separate U
  have hh : P.event (misses check U) ≤ D*(ε^16)^U.card := by
    refine le_trans (P.event_mono (B := misses check V)
      (fun _ _ h' X hX => h' X (hv hX))) ((h _ (hu.mono hv) hf).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hd
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one he.le hs (by omega)
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  rw [mul_left_comm,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hd
  rw [show 16 = 15+1 from rfl,pow_succ' ε,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ht

theorem two_causes {Q R : Ω → Point → Prop}
    (he : 0 < ε) (hs : ε ≤ 1/2)
    (hq : ∀ V ⊆ U, P.event (misses Q V) ≤ (ε^32768)^V.card)
    (hr : ∀ V ⊆ U, P.event (misses R V) ≤ (ε^32768)^V.card)
    (hc : ∀ ω ∈ P.dom, ∀ X ∈ U, Q ω X → R ω X → check ω X) :
    P.event (misses check U) ≤ (ε^8192)^U.card := by
  let e := fun V ω => misses Q V ω ∧ misses R (U \ V) ω
  have h : P.event (misses check U) ≤ ∑ V ∈ U.powerset, P.event (e V) := by
    apply P.event_union _ e
    intro ω hω h'
    refine ⟨U.filter fun X => ¬Q ω X,mem_powerset.mpr (filter_subset _ _),
      fun _ hx => (mem_filter.mp hx).2,?_⟩
    intro X hx hr'
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    exact h' X hx (hc ω hω X hx (by_contra fun hn => hh (mem_filter.mpr ⟨hx,hn⟩)) hr')
  have ht (V) (hv : V ∈ U.powerset) : P.event (e V) ≤ (ε^16384)^U.card := by
    have hv' := mem_powerset.mp hv
    by_cases hl : U.card ≤ 2*V.card
    · refine le_trans (P.event_mono (B := misses Q V) (fun _ _ he => he.1))
        ((hq V hv').trans ?_)
      rw [← pow_mul,← pow_mul]
      exact pow_le_pow_of_le_one he.le (by linarith) (by omega)
    refine le_trans (P.event_mono (B := misses R (U \ V)) (fun _ _ he => he.2))
      ((hr _ sdiff_subset).trans ?_)
    rw [← pow_mul,← pow_mul,card_sdiff_of_subset hv']
    exact pow_le_pow_of_le_one he.le (by linarith) (by omega)
  refine h.trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 16384 = 8192 + 8192 from rfl,pow_add,← mul_assoc]
  have hε : ε^8192 ≤ ε := pow_le_of_le_one he.le (by linarith) (by decide)
  exact mul_le_of_le_one_left (by positivity) (by linarith)

end BoxGrid
end Mott
