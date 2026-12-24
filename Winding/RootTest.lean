module

public import Winding.PlotRisk

/-! # Propagating a single prescribed cycle, with the same coins throughout -/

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


def belongs (F : Atlas ι p N M H) (z : Port p N M) (P : Finset (Port p N M))
    (c : Toss ι) := ∀ y ∈ P, (F.machine.run c).SameCycle z y

omit [Fintype ι] in
theorem belongs.absorb (h : belongs F z P c) (hv : Live (F.machine.run c) P v) :
    Live (F.machine.run c) {z} v := by
  obtain ⟨x,hx,hv⟩ := hv
  exact ⟨_,mem_singleton_self z,(h _ hx).trans hv⟩

omit [Fintype ι] in
theorem belongs.fit (h : belongs F z P c) (he : F.fitTest ℓ A P c X) :
    F.fitTest ℓ A {z} c X := by
  intro hX i
  have hf := he hX i
  refine ⟨hf.sound,fun x => (card_le_card ?_).trans (hf.sparse x),hf.test⟩
  intro y hy
  obtain ⟨hm,hn,hb⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hm,fun he => hn (h.absorb he),hb⟩

theorem unsafe_mono {A' : Point → Prop} (h : ∀ X, A X → A' X)
    (he : unsafePlot ℓ A') : unsafePlot ℓ A := by
  obtain ⟨X,hx,U,hu,V,hv,he⟩ := he
  exact ⟨X,hx,U,hu,V,hv,fun x hx ha => he x hx (h x ha)⟩

def secure (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (z : Port p N M) (c : Toss ι) :=
  ¬unsafePlot ℓ (F.fitTest ℓ (ℓ.useful A) {z} c)

def conditioned (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (ε : ℝ) (z : Port p N M) (D₀ : Toss ι → Prop) (ρ : ℝ) :=
  ∀ (U V : Finset Point) (f : Point → Point), Anchors ℓ A M (ε^5) U V f →
    (fair ι).law.event (fun c => ¬D₀ c ∧ belongs F z (posts F ℓ.B U f) c) ≤ ρ

theorem root_secure (h : Climb ℓ g u Z₀ L) (e : FineRate ℓ.b ε)
    (hs : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε) (z : Port p N M) :
    conditioned F ℓ A ε z (secure F ℓ A z) ((1/8:ℝ)^ℓ.capacity) := by
  intro U V f hu
  have hp := sparse_avoid hs hc hu (Subset.refl _) posts_on
  have he : (1:ℝ) ≤ 2*(L:ℝ)^3 := by
    have hi := one_le_pow₀ h.origin (n := 3)
    linarith
  refine le_trans ?_ (plot_rate h e he (hs.rare hc hp))
  apply Weighted.event_mono
  rintro c _ ⟨hn,hp⟩
  exact unsafe_mono (fun _ h' => hp.fit h') (by_contra hn)

theorem conditioned.both {D₁ : Toss ι → Prop} {σ : ℝ}
    (h : conditioned F ℓ A ε z D₀ ρ) (h' : conditioned F ℓ A ε z D₁ σ) :
    conditioned F ℓ A ε z (fun c => D₀ c ∧ D₁ c) (ρ+σ) := by
  intro U V f hu
  refine le_trans ?_ (((fair ι).law.event_or _ _).trans (add_le_add (h _ _ _ hu) (h' _ _ _ hu)))
  exact Weighted.event_mono _ fun _ _ he =>
    (not_and_or.mp he.1).imp (fun h => ⟨h,he.2⟩) (fun h => ⟨h,he.2⟩)

def rootMask (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (z : Port p N M) (c : Toss ι) (X : Point) :=
  A X ∧ F.fitTest ℓ (ℓ.useful A) {z} c X

omit [Fintype ι] in
theorem secure.fit (h : secure F ℓ A z c) (ha : ¬unsafePlot ℓ A)
    (hx : intact ℓ (rootMask F ℓ A z c) X) :
    ℓ.useful A X ∧ ∀ i, F.FitRow ℓ.B ℓ.K ℓ.a {z} c i X := by
  have h' := calm_of_two ha h
  have hu := h'.left hx
  exact ⟨hu,(accepted (h'.use hx)).2 hu⟩

end Mott.Wind
