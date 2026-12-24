module

public import Winding.Minority

/-! # A supply of possible pins in an overlap of two coordinate charts -/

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


def unclaimed (F : Atlas ι p N M H) (B : ℕ) (z : Port p N M) (f : Point → Point)
    (X : Point) (c : Toss ι) :=
  ¬∀ y ∈ cluster B (f X), (F.machine.run c).SameCycle z (F.mark 0 y)

def supplied (F : Atlas ι p N M H) (B : ℕ) (z : Port p N M) (V : Finset Point)
    (f : Point → Point) (η : ℝ) (c : Toss ι) :=
  ∑ X ∈ V, flag (unclaimed F B z f X c) ≤ V.card*(4*η)

structure Depot (ℓ : Layout H) (A : Point → Prop) (m : ℕ) (η : ℝ)
    (V : Finset Point) (f : Point → Point) : Prop where
  usable : ∀ X ∈ V, ℓ.useful A X
  core : ∀ X ∈ V, Deep H (36*ℓ.B) X (f X)
  thin : ℓ.light 1 V id
  size : 2*(m*ℓ.capacity) ≤ V.card
  many : (ℓ.capacity:ℝ) ≤ V.card*(2*η)

structure Connect (F F' : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (V : Finset Point) (f φ : Point → Point) : Prop where
  chart : ∀ X ∈ V, ℓ.useful A (φ X)
  inj : Set.InjOn φ V
  spread : ∀ U ⊆ V, U.card = ℓ.capacity → Spread ℓ.b ℓ.n 1 (U.image φ)
  same : ∀ c, F.machine.run c = F'.machine.run c
  ports : ∀ X ∈ V, ∀ y ∈ cluster ℓ.B (f X), ∃ x ∈ tiles H (φ X), F'.mark 0 y = F.mark 0 x

omit [Fintype ι] in
theorem Quota.power_small (d₀ : Quota ℓ M t k m ε ζ η) : 16*η ≤ 1 := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast d₀.size
  linarith only [mul_le_mul_of_nonneg_right hk d₀.rate.le,d₀.power]

omit [Fintype ι] in
theorem on_posts : belongs F z (posts F B U f) c ↔ ∀ X ∈ U, ¬unclaimed F B z f X c := by
  constructor
  · intro h X hX hn
    exact hn fun y hy => h _ (mem_image.mpr ⟨y,mem_biUnion.mpr ⟨_,hX,hy⟩,rfl⟩)
  intro h y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hx
  exact not_not.mp (h X hX) x hx

theorem Depot.release (hd : Depot ℓ A m η V f) (d₀ : Quota ℓ M t k m ε ζ η)
    (hc : conditioned F ℓ A ε z D₀ ((1/4:ℝ)^ℓ.capacity)) :
    (fair ι).law.event (fun c => ¬D₀ c ∧ supplied F ℓ.B z V f η c) ≤ (1/2:ℝ)^ℓ.capacity := by
  let E c := ¬D₀ c ∧ supplied F ℓ.B z V f η c
  let G X c := ¬unclaimed F ℓ.B z f X c
  have hw (c) (h : E c) : ∑ X ∈ V, flag (¬G X c) ≤ V.card*(4*η) := by
    simpa only [G,not_not,supplied] using (show supplied F ℓ.B z V f η c from h.2)
  have hk : 2*(k*ℓ.capacity) ≤ V.card :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ d₀.count)).trans hd.size
  have hp := d₀.rate
  obtain ⟨U,hu,hm,he⟩ := select_many (P := (fair ι).law) _ hk (by positivity)
    (by linarith only [d₀.power_small,hp]) hw
  have ha : Anchors ℓ A M (ε^5) U V f :=
    ⟨d₀.width,Sparse.mono hd.thin hu,hd.thin,fun _ hx => hd.usable _ (hu hx),hd.usable,
      fun _ hx => hd.core _ (hu hx),d₀.fees hm (by have := hd.size; omega)⟩
  rw [show 2*(4*η) = 8*η by ring] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1/2:ℝ)^ℓ.capacity by positivity)
  rw [← mul_pow,show (1/2:ℝ)*(1/2) = 1/4 by norm_num]
  exact (mul_le_mul_of_nonneg_right (repeat_select hp.le d₀.power _)
    (Weighted.event_nonneg _ _)).trans (he.trans ((Weighted.event_mono _ (fun _ _ h =>
      ⟨h.1.1,on_posts.mpr h.2⟩)).trans (hc _ _ _ ha)))

end Mott.Wind
