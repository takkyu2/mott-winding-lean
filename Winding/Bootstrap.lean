module

public import Winding.Harvest

/-! # The pin induction with initial-cut absorption only -/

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

theorem successful (h : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hu : Anchors ℓ A M q U V f) (ht : F.Trial ℓ (ℓ.useful A) T)
    (hP : OnCuts P) (he : posts F ℓ.B U f ⊆ P) (hd : Disjoint T (posts F ℓ.B U f))
    (hq : 0 ≤ q) (I : Current (F.search ℓ.B C S T) F.machine P c)
    (hz : z ∈ T) (hn : ¬ failure F ℓ A U V C S P z c) :
    Frame F ℓ (F.search ℓ.B C S T) P c (F.forest ℓ A P c) ∧
      (∀ i, levelAt I ℓ (F.forest ℓ A P c) i ≤ 2*q) ∧
      F.reached ℓ C S z c ∧ ℓ.trace (F.forest ℓ A P c) (F.box z) := by
  let u := F.fitTest ℓ (ℓ.useful A) P c
  have hb : Frame F ℓ (F.search ℓ.B C S T) P c (F.forest ℓ A P c) :=
    ⟨ht.inspect h.sound hc.rows,hc.rows.initial,hP,ℓ.layer _ _,fun i _ h' => forest_fit h' i⟩
  simp only [failure,lostHalf,not_or,not_lt,not_not] at hn
  refine ⟨hb,?_,hn.2.2.1,joint_trace (ht.use z hz) hn.2.2.2⟩
  have h₁ : keep ℓ U u ⊆ U := filter_subset _ _
  have h₂ : keep ℓ V u ⊆ V := filter_subset _ _
  exact hb.levels I hu.width (Sparse.mono hu.pre h₁)
    (fun X hx => joint_trace (hu.first X (h₁ hx)) (mem_filter.mp hx).2)
    (fun X hx => hu.core X (h₁ hx)) ((posts_mono h₁).trans he) (Disjoint.mono_right (posts_mono h₁) hd)
    (Sparse.mono hu.post h₂) (fun X hx => joint_trace (hu.second X (h₂ hx)) (mem_filter.mp hx).2)
    hq ht.count hu.size hn.1 hn.2.1

theorem three_quartic (hc : Costs ℓ M C S ε) :
    3*ε^5+(ε^6+15*ε^15) ≤ ε^4 := by
  have hs := hc.small
  have hp := hc.positive
  have h₁ := pow_le_pow_of_le_one hp.le (by linarith : ε ≤ 1) (by decide : 6 ≤ 15)
  have h₂ := mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le 5)
  have h₃ := mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le 4)
  linarith only [h₁,h₂,h₃,pow_nonneg hp.le 4]

theorem mean_return (h : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hu : Anchors ℓ A M (ε^5) U V f) (ht : F.Trial ℓ (ℓ.useful A) T)
    (hP : OnCuts P) (he : posts F ℓ.B U f ⊆ P) (hd : Disjoint T (posts F ℓ.B U f))
    (hp : F.Avoid ℓ (ℓ.useful A) ε P) (hT : T ⊆ P) :
    ∑ z ∈ T, (fair ι).law.event (fun c => nextPin (F.machine.run c) P z ∈ T) ≤
      T.card * ε^4 := by
  let Y := F.search ℓ.B C S T
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (three_quartic hc) (Nat.cast_nonneg _))
  refine F.machine.mean_bound (fair _) (F.machine.expose P (Y.asked F.machine)) hT
    (failure F ℓ A U V C S P) (fun _ hz => failure_rate h hc hp hu ht hz) ?_
  intro c
  exact excess_pay ht h.sound hc.rows (Y.current F.clock.toBuilt hT c) _ (G := F.forest ℓ A P c)
    (fun _ hz hn => successful h hc hu ht hP he hd (pow_nonneg hc.positive.le _)
      _ hz hn) (pow_pos hc.positive _) hc.duration hc.price

/-- Every test set obeys the power bound, even if additional absorbing pins
are placed on arbitrary sections. The sampled boxes V require no pins. -/
theorem sparse_avoid (h : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hu : Anchors ℓ A M (ε^5) U V f) (he : posts F ℓ.B U f ⊆ P) (hp : OnCuts P) :
    F.Avoid ℓ (ℓ.useful A) ε P := by
  induction hn : (univ \ P).card using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    intro T hT hP
    rcases eq_empty_or_nonempty T with hn'|hn'
    · subst T
      rw [card_empty,pow_zero]
      exact ((fair ι).law.event_le _).trans_eq (fair ι).total
    have hsub : univ \ (T ∪ P) ⊂ univ \ P := by
      refine ⟨sdiff_subset_sdiff (subset_refl _) subset_union_right,?_⟩
      obtain ⟨a,ha⟩ := hn'
      intro hw
      exact (mem_sdiff.mp (hw (mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hP ha⟩))).2
        (mem_union_left _ ha)
    have hh := union_cuts hT.oncuts hp
    have he' := he.trans (subset_union_right (s₁ := T))
    have hi := ih _ ((card_lt_card hsub).trans_eq hn) he' hh rfl
    exact F.machine.avoid (fair _) hP hc.positive (mean_return h hc hu hT hh he'
      (Disjoint.mono_right he hP) hi subset_union_left)

end Mott.Wind
