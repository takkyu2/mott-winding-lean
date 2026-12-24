module

public import Winding.Depot

/-! # Trial sets in the overlap, with one point selected from each cluster -/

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


abbrev Picks (U : Finset Point) (B : ℕ) := ↥U → Fin (B+1)

def checkpoint (F : Atlas ι p N M H) (f : Point → Point)
    (w : Picks U B) (X : ↥U) : Port p N M :=
  F.mark 0 (fun i => f X.val i + (w X).val)

def checkpoints (F : Atlas ι p N M H) (f : Point → Point) (w : Picks U B) :=
  univ.image (checkpoint F f w)

omit [Fintype ι] in
theorem unclaimed_picks (h : ∀ X ∈ U, unclaimed F B z f X c) :
    ∃ w : Picks U B, ∀ v ∈ checkpoints F f w, ¬(F.machine.run c).SameCycle z v := by
  have he (X : ↥U) : ∃ u : Fin (B+1),
      ¬ (F.machine.run c).SameCycle z (F.mark 0 (fun i => f X.val i + u.val)) := by
    have hn := h _ X.property
    unfold unclaimed at hn
    push Not at hn
    obtain ⟨y,hy,hn⟩ := hn
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact ⟨u,hn⟩
  choose w hw using he
  refine ⟨w,?_⟩
  intro v hv
  obtain ⟨X,_,rfl⟩ := mem_image.mp hv
  exact hw X

theorem Connect.trial (h : Connect F F' ℓ A V f φ) (hu : U ⊆ V) (hm : U.card = ℓ.capacity)
    (hs : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (w : Picks U ℓ.B) :
    F.Trial ℓ (ℓ.useful A) (checkpoints F' f w) ∧ (checkpoints F' f w).card = ℓ.capacity := by
  let g := checkpoint F' f w
  have hf (X : ↥U) : F.Listed (g X) ∧ F.box (g X) = φ X.val := by
    have hi := hu X.property
    obtain ⟨x,hx,he⟩ := h.ports _ hi _ (mem_image.mpr ⟨w X,mem_univ _,rfl⟩)
    unfold g checkpoint
    rw [he]
    exact ((hs.sound _ (h.chart _ hi)).label hx 0).2
  have hi : Function.Injective (F.box ∘ g) := by
    intro X Y he
    simp only [Function.comp_apply,(hf _).2] at he
    exact Subtype.ext (h.inj (hu X.property) (hu Y.property) he)
  have hl (X) (_ : X ∈ U.image φ) :
      ((checkpoints F' f w).filter fun z => F.box z = X).card ≤ ℓ.K := by
    refine le_trans (card_le_one.mpr ?_) ℓ.positive
    intro y hy z hz
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hy
    obtain ⟨Z,_,rfl⟩ := mem_image.mp hz
    exact congrArg g (hi (hy'.trans hz'.symm))
  constructor
  · refine regroup (h.spread U hu hm) hc.spatial ?_ hl ?_ ?_ ?_
    · intro y hy
      obtain ⟨Y,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_,Y.property,(hf Y).2.symm⟩
    · intro y hy
      obtain ⟨Y,_,rfl⟩ := mem_image.mp hy
      exact (hf Y).1
    · intro X hx
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      exact h.chart _ (hu hx')
    intro y hy v hv _
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hy
    obtain ⟨Z,_,rfl⟩ := mem_image.mp hv
    rfl
  rw [checkpoints,card_image_of_injective _ (Function.Injective.of_comp hi),
    card_univ,Fintype.card_coe,hm]

theorem Connect.missed (h : Connect F F' ℓ A V f φ) (hu : U ⊆ V) (hm : U.card = ℓ.capacity)
    (hs : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hp : F.Avoid ℓ (ℓ.useful A) ε P) (z : Port p N M) :
    (fair ι).law.event (fun c => belongs F z P c ∧ ∀ X ∈ U, unclaimed F' ℓ.B z f X c) ≤
      (((ℓ.B:ℝ)+1)*ε)^ℓ.capacity := by
  let E (w : Picks U ℓ.B) (c : Toss ι) :=
    ∀ v ∈ checkpoints F' f w, ¬Live (F.machine.run c) P v
  have he (w : Picks U ℓ.B) (_ : w ∈ univ) : (fair ι).law.event (E w) ≤ ε^ℓ.capacity := by
    obtain ⟨ht,he⟩ := h.trial hu hm hs hc w
    exact (hp.event hc.positive.le ht).trans_eq (by rw [he])
  refine ((fair ι).law.event_union univ E ?_).trans ((sum_le_sum he).trans_eq ?_)
  · rintro c _ ⟨hb,hd⟩
    obtain ⟨w,hw⟩ := unclaimed_picks hd
    refine ⟨w,mem_univ _,?_⟩
    rintro v hv ⟨x,hx,hh⟩
    apply hw v hv
    rw [← h.same]
    exact (hb x hx).trans hh
  rw [sum_const,nsmul_eq_mul,card_univ]
  simp only [Picks,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hm,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,mul_pow]

end Mott.Wind
