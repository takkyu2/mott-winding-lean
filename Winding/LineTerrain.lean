module

public import Winding.LineCheck

/-! # Terrain of the full support under monotone certificates -/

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
variable {E : Point → Prop} {e : Point → ℝ}
  {D₀ : District D F α ℓ δ A}

def surface (ℓ : Layout H) (A E : Point → Prop) := ℓ.jointTree A E 0

def provides (D : Signal B) (F : Atlas B.Mark p N M H) (α : Stamp N M ≃ τ)
    (ℓ : Layout H) (δ : Site L) (A E : Point → Prop) :=
  ∀ X, surface ℓ A E X → check D F α ℓ δ A D.wire X

def localMeter (D : Signal B) (α : Stamp N M ≃ τ) (ℓ : Layout H)
    (δ : Site L) (W : Port p n m → ℝ) (e : Point → ℝ) :=
  ∀ x, x ∈ ℓ.plot → Meter B D.π D.wire W δ (D.links α H ℓ.B (origin H δ (parent H x)))
    (Real.sqrt (e x))

omit [NeZero L] [Fintype τ] [DecidableEq τ] [NeZero (3*H)] in
theorem surface.left (h : surface ℓ A E X) : ℓ.useful A X := (useful_iff.mp h).1

omit [NeZero L] [Fintype τ] [DecidableEq τ] [NeZero (3*H)] in
theorem surface.right (h : surface ℓ A E X) : ℓ.useful E X := (useful_iff.mp h).2

omit [NeZero (3*H)] in
theorem provides_check (D : Signal B) (F : Atlas B.Mark p N M H) (α : Stamp N M ≃ τ)
    (ℓ : Layout H) (δ : Site L) (A : Point → Prop) :
    provides D F α ℓ δ A (check D F α ℓ δ A D.wire) :=
  fun _ h => accepted (surface.right h)

namespace District
variable (d₀ : District D F α ℓ δ A) (hp : provides D F α ℓ δ A E)
include d₀ hp

omit [NeZero (3*H)] in
theorem plan (hx : Safe H (12*ℓ.B) (surface ℓ A E) x) :
    ∃ ω : Test B, Plan (D.repin ω) F α ℓ δ (origin H δ (parent H x)) x ∧
    recorded (D.repin ω) α H ℓ.B (origin H δ (parent H x)) D.wire := by
  obtain ⟨ω,hw,hr⟩ := hp _ hx.center
  exact ⟨ω,prepare d₀.order d₀.machine (fun _ ht => surface.left (hx _ ht)) hw
    (d₀.names _ (surface.left hx.center)),hr⟩

omit [NeZero (3*H)] in
theorem nearby (hx : Safe H (12*ℓ.B) (surface ℓ A E) x) :
    ∃ y, Near (ℓ.B/16) x y ∧ member D F y := by
  obtain ⟨ω,h₀,hg⟩ := d₀.plan hp hx
  exact h₀.new_seat hg

theorem pair (hx : Safe H (12*ℓ.B) (surface ℓ A E) x)
    (hy : Near (ℓ.B/3) x y) (hm : member D F x) (hm' : member D F y)
    (hW : Meter B D.π D.wire W δ (D.links α H ℓ.B (origin H δ (parent H x))) ρ) :
    |voltage D.π F W x - voltage D.π F W y| ≤ lineCost ℓ.B ℓ.a*ρ := by
  obtain ⟨ω,h₀,hg⟩ := d₀.plan hp hx
  exact h₀.compare (ω := (D.c,D.root)) d₀.exponent hW hg hy hm hm'

theorem terrain (hW : localMeter D α ℓ δ W e) (he : ∀ x, 0 ≤ e x) :
    Terrain H ℓ.B (surface ℓ A E) (member D F) (voltage D.π F W) e (lineCost ℓ.B ℓ.a ^ 2) := by
  refine ⟨ℓ.speed,ℓ.gap,sq_nonneg _,he,fun x hx => d₀.nearby hp
    (fun _ ht => hx _ (ht.mono (by omega))),?_⟩
  intro x y hx hy hm hm' v hv hq
  have hh := d₀.pair hp hx hy hm hm' (hW _ (Layout.plot_bottom.mpr (surface.left hx.center).1))
  have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (he x)] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_left (hq _ (.refl _ _) hm) (sq_nonneg _))

end District

end Mott.Wind.Lines
