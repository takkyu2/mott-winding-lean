module

public import Winding.StarLight

/-! # A displaced family still gives one admissible avoidance trial -/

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

theorem grouped {E : Type} {s : ℝ} {g : E → Point} {W : Finset E} (h : Sparse b d s 1 V id)
    (hs : ∀ z ∈ W, g z ∈ V)
    (hc : ∀ X ∈ V, (W.filter fun z => g z = X).card ≤ K) :
    Sparse b d s K W g := by
  intro j hj X
  have hm : ∀ z ∈ W.filter (fun z => parent (b^j) (g z) = X), g z ∈ fiberAt (b^j) V X :=
    fun z hz => mem_filter.mpr ⟨hs z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  have ht := count_by hm (k := K) (fun x hx =>
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (hc _ (mem_filter.mp hx).1))
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht)
    (by positivity : 0 ≤ (4:ℝ)^j)) ?_
  rw [Nat.cast_mul,mul_comm _ (K:ℝ),mul_left_comm]
  have hu := h j hj X
  rw [one_mul] at hu
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

theorem cover (h : group ℓ V)
    (hs : ∀ z ∈ T, F.box z ∈ V) (hc : ∀ X ∈ V, (T.filter fun z => F.box z = X).card ≤ ℓ.K)
    (hl : ∀ z ∈ T, F.Listed z) (ha : ∀ X ∈ V, A X)
    (ht : ∀ z ∈ T, ∀ v ∈ T, Near 1 (F.box z) (F.box v) → v.1.1 = z.1.1) :
    F.Trial ℓ A T := by
  refine ⟨hl,fun z hz => ha _ (hs z hz),ht,(count_by hs hc).trans ?_,grouped h.2.1 hs hc⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ h.1

theorem allowed (g : Entries M H ℓ.B ℓ.K V) (h : group ℓ V) (ha : ∀ X ∈ V, A X)
    (hs : ∀ X ∈ V, F.Sound ℓ.B X) : F.Trial ℓ A (F.subjects g) := by
  have he (z) (hz : z ∈ F.subjects g) :
      ∃ u : ↥V, z ∈ F.select g u ∧ F.Listed z ∧ F.box z = u.val ∧ z.1.1 = (g u).val.1 := by
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hz
    exact ⟨u,hu,selection u (hs _ u.property) hu⟩
  apply cover h _ _ _ ha
  · intro z hz v hv hn
    obtain ⟨u,_,_,h₁,h₂⟩ := he z hz
    obtain ⟨u',_,_,h₃,h₄⟩ := he v hv
    rw [h₁,h₃] at hn
    have hh' : u = u' := Subtype.ext (h.2.2 _ u.property _ u'.property hn)
    rw [h₂,h₄,hh']
  · intro z hz
    obtain ⟨u,_,_,h',_⟩ := he z hz
    exact h'.symm ▸ u.property
  · intro X hX
    apply le_trans (card_le_card _) (select_card g ⟨X,hX⟩ (hs _ hX)).le
    intro z hz
    obtain ⟨u,hu,_,he',_⟩ := he z (mem_filter.mp hz).1
    have hh' : (⟨X,hX⟩ : ↥V) = u := Subtype.ext ((mem_filter.mp hz).2.symm.trans he')
    rwa [hh']
  intro z hz
  obtain ⟨_,_,hl,_⟩ := he z hz
  exact hl

variable [Fintype ι]

theorem group_dark (h : F.Avoid ℓ A ε P) (he : 0 < ε)
    (ha : ∀ X, A X → F.Sound ℓ.B X)
    (ho : options M H ℓ.B ℓ.K * ε^ℓ.K ≤ ε^32768)
    (hv : group ℓ V) :
    (fair ι).law.event (misses (F.darkTest ℓ A P) V) ≤ (ε^32768)^V.card := by
  by_cases hx : ∀ X ∈ V, A X
  swap
  · rw [event_none (fun c h' => hx fun X hX =>
      by_contra fun hn => h' X hX fun h₀ => (hn h₀).elim)]
    positivity
  have ht (X) (hX : X ∈ V) := ha _ (hx X hX)
  let event := fun (g : Entries M H ℓ.B ℓ.K V) (c : Toss ι) =>
    ∀ z ∈ F.subjects g, ¬ Live (F.machine.run c) P z
  have hp (g) : (fair ι).law.event (event g) ≤ ε^(ℓ.K*V.card) := by
    rw [Nat.mul_comm,← subjects_card g ht]
    exact h.event he.le (allowed _ hv hx ht)
  refine ((fair ι).law.event_union univ event (fun c _ hc => by
    obtain ⟨g,hg⟩ := entries_witness hc; exact ⟨g,mem_univ _,hg⟩)).trans
      ((sum_le_sum (fun g _ => hp g)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,pow_mul]
  have hc := entries_size M H ℓ.B ℓ.K V
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) ?_
  rw [Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ho _

end Mott.Wind.Star
