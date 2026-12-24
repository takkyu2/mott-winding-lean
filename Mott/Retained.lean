module

public import Mott.Orchard

/-! # Markov's bound for the lost absorbers and the risk to one start -/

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


theorem flag_count {Z : Type} (T : Finset Z) (a : Z → Prop) [DecidablePred a] :
    (∑ x ∈ T, flag (a x)) = ((T.filter a).card:ℝ) := by
  rw [← sum_boole]
  exact sum_congr rfl fun x _ => by by_cases h : a x <;> simp [flag,h]

theorem half_lost {Q : Weighted Ω} {test : Ω → Point → Prop}
    (hs : U.card = ℓ.capacity) (h : ∀ X ∈ U, Q.event (fun ω => ¬ℓ.useful (test ω) X) ≤ δ) :
    Q.event (fun ω => shortage ℓ U (test ω)) ≤ 2*δ := by
  let f := fun X ω => flag (¬ℓ.useful (test ω) X)
  have hf : ∀ ω ∈ Q.dom, 0 ≤ 2*∑ X ∈ U, f X ω :=
    fun _ _ => mul_nonneg zero_le_two (sum_nonneg (fun _ _ => flag_nonneg _))
  have hh (ω) (_ : ω ∈ Q.dom) (hw : shortage ℓ U (test ω)) :
      (U.card:ℝ) ≤ 2*∑ X ∈ U, f X ω := by
    unfold f
    rw [flag_count U (fun X => ¬ℓ.useful (test ω) X)]
    have ht := card_filter_add_card_filter_not (s := U) (ℓ.useful (test ω))
    unfold shortage keep at hw
    exact_mod_cast (by omega :
      U.card ≤ 2*(U.filter (fun X => ¬ℓ.useful (test ω) X)).card)
  have ht := Q.markov hf hh
  rw [Weighted.eval_mul,Weighted.eval_sum] at ht
  have hn : 0 < U.card := hs.symm ▸ ℓ.cap
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (U.card:ℝ))
  refine ht.trans ((mul_le_mul_of_nonneg_left (sum_le_sum h) zero_le_two).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]; ring

variable [Fintype ι]

theorem Costs.small15 (h : Costs ℓ M C S ε) : ε^15 ≤ 1/2 :=
  (pow_le_of_le_one h.positive.le (by have := h.small; linarith) (by decide)).trans
    (by have := h.small; linarith)

theorem Costs.quartic (h : Costs ℓ M C S ε) : ε^5+(ε^6+9*ε^15) ≤ ε^4 := by
  have hs := h.small
  have hp := h.positive
  have h₁ : ε^15 ≤ ε^6 := pow_le_pow_of_le_one hp.le (by linarith) (by decide)
  have h₂ := mul_le_mul_of_nonneg_left hs (pow_nonneg hp.le 5)
  have h₃ := mul_le_mul_of_nonneg_left hs (pow_nonneg hp.le 4)
  linarith only [h₁,h₂,h₃,pow_nonneg hp.le 4]

namespace Season
variable (h : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
  (hp : F.Avoid ℓ (ℓ.useful A) ε P)

include h hc hp

theorem lost (hx : ℓ.useful A X) :
    (fair ι).law.event (fun c => ¬ℓ.useful (F.fitTest ℓ (ℓ.useful A) P c) X) ≤ 3*ε^15 := by
  refine ((h.rare hc hp).leaf hc.small15 ℓ.height hx.1).trans ?_
  linarith only [hc.tall]

theorem pass_bound (hu : Seed ℓ A U) (ht : F.Trial ℓ (ℓ.useful A) T)
    (hP : OnCuts P) (he : F.pins U ⊆ P) (hd : Disjoint T (F.pins U)) (hz : z ∈ T) :
    (fair ι).law.event (fun c => ¬ F.passes ℓ C S P T (F.forest ℓ A P) z c) ≤
      ε^6+9*ε^15 := by
  let f := F.fitTest ℓ (ℓ.useful A) P
  let W := (fair ι).law
  have hl := half_lost (Q := W) (test := f) hu.size
    (fun X hX => h.lost hc hp (hu.good X hX))
  have hb := h.backward z (ht.listed _ hz) (ht.use _ hz)
  have hf := h.lost hc hp (ht.use _ hz)
  have h₁ := W.event_or (fun c => ¬ F.reached ℓ C S z c)
    (fun c => ¬ℓ.useful (f c) (F.box z))
  have h₂ := W.event_or (fun c => shortage ℓ U (f c))
    (fun c => ¬ F.reached ℓ C S z c ∨ ¬ℓ.useful (f c) (F.box z))
  refine le_trans (W.event_mono ?_) (h₂.trans ((add_le_add hl
    (h₁.trans (add_le_add hb hf))).trans_eq (by ring)))
  intro c _ hn
  by_contra! ht'
  exact hn ⟨hu.ground ht h.sound hc.rows hc.spatial hP he hd ht'.1,
    ht'.2.1,joint_trace (ht.use _ hz) ht'.2.2⟩

end Season
end Atlas
end Mott
