module

public import Winding.LineBridge

/-! # A single reference for all necessary deletions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Lines
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal
variable {D D' : Signal B}
variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable [NeZero (3*H)] {F : Atlas B.Mark p N M H} {y' z : Point} {A : Point → Prop}

def member (D : Signal B) (F : Atlas B.Mark p N M H) (x : Point) :=
  D.active (0,0) (F.name x)

def voltage (π : Reel p n m) (F : Atlas B.Mark p N M H) (W : Port p n m → ℝ) (x : Point) :=
  read π W (0,0) (F.name x)

/-- A local observation centered in the box of x, with one reference setting
    for all nearby deletions. -/
structure Plan (D : Signal B) (F : Atlas B.Mark p N M H) (α : Stamp N M ≃ τ)
    (ℓ : Layout H) (δ s : Site L) (x : Point) : Prop where
  order : Ordered B α
  machine : F.machine = D.board α
  fit : F.FitRow ℓ.B ℓ.K ℓ.a {rootPort N M D.root} D.c 0 (parent H x)
  names : ∀ q, Interior q 2 →
    localName (B := B) H δ s (F.seats (parent H x) q)
  sparse : ∀ z, Near (4*ℓ.B) x z →
    ((ball (8*ℓ.B) z).filter (fun y => ¬member D F y)).card ≤ 27*ℓ.K

omit [NeZero L] [Fintype τ] [NeZero (3*H)]

theorem prepare (ho : Ordered B α) (he : F.machine = D.board α)
    (hx : Safe H (12*ℓ.B) A x)
    (hp : Star.test F ℓ A {rootPort N M D.root} D.c (parent H x))
    (hn : ∀ q, Interior q 2 → localName (B := B) H δ s (F.seats (parent H x) q)) :
    Plan D F α ℓ δ s x := by
  refine ⟨ho,he,hp.1 hx.center 0,hn,?_⟩
  intro z hz
  have hg := ℓ.gap
  let G := fun X => Near 1 (parent H x) X ∧ A X
  have hq (X) (hX : G X) := hp.2 X hX.1 hX.2 0
  have hs : Safe H (8*ℓ.B) G z := by
    intro t ht
    have hh := (hz.trans ht).mono (by omega : 4*ℓ.B+8*ℓ.B ≤ 12*ℓ.B)
    exact ⟨close_box ℓ.width hh (by omega),hx _ hh⟩
  have h := quiet_bound (by omega : 8*ℓ.B ≤ H) ℓ.width hq hs
  have hd (y) : F.dark {rootPort N M D.root} D.c 0 y ↔ ¬member D F y := by
    rw [Atlas.dark,he,member,D.section_iff ho]
    rfl
  simp only [hd] at h
  exact h

namespace Plan
variable (h₀ : Plan D F α ℓ δ s x)
include h₀

theorem view :
    View (D.board α) (F.seats (parent H x)) (F.time (parent H x)) (F.pick (parent H x)) := by
  rw [← h₀.machine]
  exact h₀.fit.sound.view

theorem clock : Clocked (D.board α) := by rw [← h₀.machine]; exact F.clock

theorem find (hz : Near (4*ℓ.B) x z) : ∃ y, Near (ℓ.B/16) z y ∧ member D F y :=
  dense ((h₀.sparse _ hz).trans (le_trans (by omega : 27*ℓ.K ≤ 54*ℓ.K) ℓ.room))

theorem center : ∃ p, Interior p H ∧ venue H (parent H x) p = x :=
  venue_at ((mem_tiles ℓ.width).mpr rfl) h₀.fit.sound.pad

theorem locate (hz : Near (4*ℓ.B) x z) :
    ∃ p, Interior p (9*ℓ.B+2) ∧ venue H (parent H x) p = z := by
  have hg := ℓ.gap
  have hv := ℓ.speed
  obtain ⟨p,hp,hpx⟩ := h₀.center
  obtain ⟨q,hq,he⟩ := venue_near hp (X := parent H x) (y := z) (R := 4*ℓ.B)
    (by rwa [hpx]) (by omega)
  exact ⟨q,hp.shift (by omega),hq⟩

end Plan

end Mott.Wind.Lines
