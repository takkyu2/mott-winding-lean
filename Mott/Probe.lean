module

public import Mott.HighRows
public import Mott.Peak

/-! # Sparse trial sets with possibly different starting cuts -/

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


structure RangeOK (ℓ : Layout H) (C S M : ℕ) : Prop where
  short : C+S < M+1
  inside : (C+S)*ℓ.B+32*ℓ.B ≤ H

def goal (F : Atlas ι p N M H) (B S : ℕ) (X : Point) (u : Fin p) :=
  u = F.name (F.home u) ∧ Deep H (S*B+32*B) X (F.home u)

def search (F : Atlas ι p N M H) (B C S : ℕ) (T : Finset (Port p N M)) :
    Survey (Port p N M) :=
  ⟨T,N,C,fun z v => F.goal B S (F.box z) v.2⟩

structure Trial (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (T : Finset (Port p N M)) : Prop where
  listed : ∀ z ∈ T, F.Listed z
  use : ∀ z ∈ T, A (F.box z)
  same : ∀ z ∈ T, ∀ v ∈ T, Near 1 (F.box z) (F.box v) → v.1.1 = z.1.1
  count : T.card ≤ ℓ.K * ℓ.capacity
  light : ℓ.light ℓ.K T F.box

theorem RangeOK.full (h : RangeOK ℓ C S M) : (C+S)*ℓ.B+3 ≤ H := by
  have := ℓ.speed; have := h.inside; omega

theorem RangeOK.initial (h : RangeOK ℓ C S M) : C*ℓ.B+8*ℓ.B ≤ H := by
  have := h.inside; rw [Nat.add_mul] at this; omega

theorem RangeOK.last (h : RangeOK ℓ C S M) : S*ℓ.B+3 ≤ H := by
  have hs := ℓ.speed; have := h.inside; rw [Nat.add_mul] at this; omega

theorem Trial.oncuts (h : F.Trial ℓ A T) : OnCuts T := fun _ hz => (h.listed _ hz).cut

namespace Trial
variable (h : F.Trial ℓ A T) (ha : ∀ X, A X → F.Sound ℓ.B X)
  (hr : RangeOK ℓ C S M)

include h ha hr

theorem inspect : F.Inspects ℓ.B ℓ.K (F.search ℓ.B C S T) := by
  have ht := hr.short; have hu := hr.initial; have hb := ℓ.speed
  refine ⟨rfl,by change C < M+1; omega,by change C*ℓ.B+3 ≤ H; omega,
    h.oncuts,fun _ z hz => ⟨h.listed z hz,ha _ (h.use z hz)⟩,?_⟩
  intro X
  change (T.filter fun z => F.box z = X).card ≤ ℓ.K
  exact_mod_cast Sparse.bottom h.light X

variable [Fintype ι] (I : Current (F.search ℓ.B C S T) F.machine P c)

theorem fresh (hz : z ∈ T) : I.Fresh z ((C+S)*(N+1)) := by
  have hs := ha _ (h.use z hz)
  obtain ⟨u,hu,he,he'⟩ := hs.center (h.listed z hz) rfl ℓ.width
  refine hs.view.fresh hs.speed (hu.mono hr.full) hr.short he' ?_ I
  intro v hv t ht
  let w := (t,F.seats (F.box z) v)
  have hv' : F.loc w = venue H (F.box z) v :=
    hs.read v (hu.shift (by have := hr.full; omega))
  have hn : Near ((C+S)*ℓ.B) (F.loc z) (F.loc w) := by
    rw [hv',← he]
    exact Interior_near hu hv (by have := hr.full; omega)
  have hq := h.same z hz w ht (close_box ℓ.width hn (by have := hr.full; omega))
  exact Prod.ext hq (h.listed w ht).cut

theorem all_fresh (z : Port p N M) (hz : z ∈ T) :
    I.Fresh z ((F.search ℓ.B C S T).length (F.machine.run c) z) := by
  have hl := (h.inspect ha hr).limit c z
  exact fun j hj hd => h.fresh ha hr I hz j hj
    (hd.trans (hl.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))

end Trial
end Atlas
end Mott
