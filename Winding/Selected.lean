module

public import Winding.Quota

/-! # From density in a random box to a bound for a preassigned family of pins -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

variable {Ω : Type} {A : Point → Prop} {P : Weighted Ω} {test : Ω → Point → Prop}
  {V U : Finset Point} {k l j n : ℕ} {θ : ℝ}

variable {p B t : ℕ} [NeZero p] [NeZero L] {a : Fin p} {q : Tip (Site L) p}

variable {η : ℝ} {m : ℕ} {E : Ω → Prop} {Q : Ω → Tip (Site L) p}


variable {ρ : ℝ} {D₀ : Ω → Prop}

def pinned (L : ℕ) [NeZero L] (ℓ : Layout H) (a : Fin p) (Q : Ω → Tip (Site L) p)
    (U : Finset Point) (f : Point → Point) (ω : Ω) :=
  ∀ X ∈ U, whole L ℓ.B a (Q ω) (f X)

def exceptional (ℓ : Layout H) (M : ℕ) (ε : ℝ) (A : Point → Prop)
    (a : Fin p) (Q : Ω → Tip (Site L) p) (P : Weighted Ω) (D₀ : Ω → Prop) (ρ : ℝ) :=
  ∀ (U V : Finset Point) (f : Point → Point), Anchors ℓ A M (ε^5) U V f →
    P.event (fun ω => ¬D₀ ω ∧ pinned L ℓ a Q U f ω) ≤ (1/2:ℝ)^ℓ.capacity*ρ

theorem Quota.sample_loss (d : Quota ℓ M t k m ε ζ η) (h : Climb ℓ g u z L)
    (hw : 4*m ≤ 2^(8*u)) (w : BoxDraw ℓ (212*u) (fine u)) (v : Site t)
    (hP : P.total = 1) (hr : 0 ≤ ρ)
    (he : exceptional ℓ M ε A a Q P D₀ ρ) :
    P.event (fun ω => ¬D₀ ω ∧ sampled ℓ (212*u) (fine u) η a (Q ω) w v) ≤
      flag (lostHalf ℓ (grid ℓ (212*u) (fine u) w) A) + ρ := by
  by_cases hn : lostHalf ℓ (grid ℓ (212*u) (fine u) w) A
  · rw [flag_one hn]
    exact ((P.event_le _).trans_eq hP).trans (le_add_of_nonneg_right hr)
  rw [flag_zero hn,zero_add]
  let E (ω) := ¬D₀ ω ∧ sampled ℓ (212*u) (fine u) η a (Q ω) w v
  obtain ⟨U,V,hu,hb⟩ := d.choose (Q := Q) (P := P) (E := E) (a := a)
    h hw w hn v (fun _ h' => h'.2)
  exact le_of_mul_le_mul_left (hb.trans ((P.event_mono (fun _ _ hh =>
    ⟨hh.1.1,hh.2⟩)).trans (he U V _ hu))) (by positivity)

/-- The filter E may depend on the entire history. It is carried inside
both observables. The exceptional probability is always unconditional. -/
theorem Quota.retain (E : Ω → Prop) (d : Quota ℓ M t k m ε ζ η) (h : Climb ℓ g u z L)
    (hw : 4*m ≤ 2^(8*u)) (hP : P.total = 1) (hr : 0 ≤ ρ)
    (he : exceptional ℓ M ε A a Q P D₀ ρ) :
    P.eval (fun ω => if E ω then oneBox ζ (ℓ.area L (212*u)) a (Q ω) else 0) ≤
      P.event (fun ω => D₀ ω ∧ E ω) + 2*(lacks ℓ (212*u) (fine u) A + ρ) := by
  have := d.nonzero
  let W := unif (BoxDraw ℓ (212*u) (fine u))
  let T := unif (Site t)
  let F (ω : Ω) w (v : Site t) := flag (¬D₀ ω ∧ sampled ℓ (212*u) (fine u) η a (Q ω) w v)
  have hi (ω : Ω) (_ : ω ∈ P.dom) :
      (if E ω then oneBox ζ (ℓ.area L (212*u)) a (Q ω) else 0) ≤
      flag (D₀ ω ∧ E ω) + 2*W.eval (fun w => T.eval (F ω w)) := by
    have hn : 0 ≤ 2*W.eval (fun w => T.eval (F ω w)) :=
      mul_nonneg zero_le_two (Weighted.eval_nonneg _
        (fun _ _ => Weighted.eval_nonneg _ (fun _ _ => flag_nonneg _)))
    by_cases hE : E ω
    swap
    · rw [ite_eq_right hE]
      exact add_nonneg (flag_nonneg _) hn
    rw [ite_eq_left hE]
    by_cases hh : D₀ ω
    · rw [flag_one (And.intro hh hE)]
      refine le_add_of_le_of_nonneg ?_ hn
      exact (Weighted.event_le _ _).trans_eq (unif_total _)
    rw [flag_zero (show ¬(D₀ ω ∧ E ω) from fun h => hh h.1),zero_add]
    refine (reselect d.inner d.ratio (fine_sub u) d.loss d.rate a (Q ω)).trans ?_
    exact mul_le_mul_of_nonneg_left (Weighted.eval_mono _ fun _ _ =>
      Weighted.event_mono _ (fun _ _ h' => ⟨hh,h'⟩)) zero_le_two
  refine (P.eval_mono hi).trans ?_
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.event_flag,P.eval_swap]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [lacks,Weighted.event_flag]
  have hu : W.total = 1 := unif_total _
  rw [← Weighted.const_eval _ hu ρ,← Weighted.eval_add]
  apply Weighted.eval_mono
  intro w _
  rw [P.eval_swap]
  exact T.eval_upper (unif_total _) (fun v _ => d.sample_loss h hw w v hP hr he)

end Mott.Wind
