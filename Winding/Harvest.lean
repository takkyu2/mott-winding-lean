module

public import Winding.Excess

/-! # Survival of both the initial anchors and the unpinned transport sample -/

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

structure Anchors (ℓ : Layout H) (A : Point → Prop) (M : ℕ) (q : ℝ)
    (U V : Finset Point) (f : Point → Point) : Prop where
  width : 80*ℓ.B ≤ H
  pre : ℓ.light 1 U id
  post : ℓ.light 1 V id
  first : ∀ X ∈ U, ℓ.useful A X
  second : ∀ X ∈ V, ℓ.useful A X
  core : ∀ X ∈ U, Deep H (36*ℓ.B) X (f X)
  size : ample ℓ M q U V

def lostHalf (ℓ : Layout H) (U : Finset Point) (A : Point → Prop) :=
  2*(keep ℓ U A).card < U.card

theorem half_rate {Ω : Type} {Q : Weighted Ω} {test : Ω → Point → Prop}
    (hδ : 0 ≤ δ) (h : ∀ X ∈ U, Q.event (fun ω => ¬ℓ.useful (test ω) X) ≤ δ) :
    Q.event (fun ω => lostHalf ℓ U (test ω)) ≤ 2*δ := by
  rcases eq_empty_or_nonempty U with hu|hu
  · subst U
    rw [event_none (fun _ h => by simp [lostHalf] at h)]
    positivity
  let f := fun X ω => flag (¬ℓ.useful (test ω) X)
  have hf : ∀ ω ∈ Q.dom, 0 ≤ 2*∑ X ∈ U, f X ω :=
    fun _ _ => mul_nonneg zero_le_two (sum_nonneg (fun _ _ => flag_nonneg _))
  have hh (ω) (_ : ω ∈ Q.dom) (hw : lostHalf ℓ U (test ω)) :
      (U.card:ℝ) ≤ 2*∑ X ∈ U, f X ω := by
    unfold f
    rw [flag_count U (fun X => ¬ℓ.useful (test ω) X)]
    have ht := card_filter_add_card_filter_not (s := U) (ℓ.useful (test ω))
    unfold lostHalf keep at hw
    exact_mod_cast (by omega :
      U.card ≤ 2*(U.filter (fun X => ¬ℓ.useful (test ω) X)).card)
  have ht := Q.markov hf hh
  rw [Weighted.eval_mul,Weighted.eval_sum] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hu) : 0 < (U.card:ℝ))
  refine ht.trans ((mul_le_mul_of_nonneg_left (sum_le_sum h) zero_le_two).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]; ring

variable [Fintype ι]
def failure (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (U V : Finset Point) (C S : ℕ) (P : Finset (Port p N M)) (z : Port p N M)
    (c : Toss ι) :=
  let a := F.fitTest ℓ (ℓ.useful A) P c
  lostHalf ℓ U a ∨ lostHalf ℓ V a ∨ ¬F.reached ℓ C S z c ∨ ¬ℓ.useful a (F.box z)

theorem failure_rate (h : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hp : F.Avoid ℓ (ℓ.useful A) ε P) (hu : Anchors ℓ A M q U V f)
    (ht : F.Trial ℓ (ℓ.useful A) T) (hz : z ∈ T) :
    (fair ι).law.event (failure F ℓ A U V C S P z) ≤ ε^6+15*ε^15 := by
  let a := F.fitTest ℓ (ℓ.useful A) P
  let W := (fair ι).law
  have hn : 0 ≤ 3*ε^15 := by have := hc.positive; positivity
  have hl := half_rate (Q := W) (test := a) (U := U) hn
    (fun X hX => h.lost hc hp (hu.first X hX))
  have hl' := half_rate (Q := W) (test := a) (U := V) hn
    (fun X hX => h.lost hc hp (hu.second X hX))
  have hb := h.backward z (ht.listed _ hz) (ht.use _ hz)
  have hf := h.lost hc hp (ht.use _ hz)
  have h₁ := W.event_or (fun c => ¬ F.reached ℓ C S z c) (fun c => ¬ℓ.useful (a c) (F.box z))
  have h₂ := W.event_or (fun c => lostHalf ℓ V (a c))
    (fun c => ¬ F.reached ℓ C S z c ∨ ¬ℓ.useful (a c) (F.box z))
  have h₃ := W.event_or (fun c => lostHalf ℓ U (a c))
    (fun c => lostHalf ℓ V (a c) ∨ ¬ F.reached ℓ C S z c ∨ ¬ℓ.useful (a c) (F.box z))
  exact h₃.trans ((add_le_add hl (h₂.trans (add_le_add hl'
    (h₁.trans (add_le_add hb hf))))).trans_eq (by ring))

end Mott.Wind
