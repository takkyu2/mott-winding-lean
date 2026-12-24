module

public import Winding.BridgeRoots

/-! # Changing the time-zero root leaves the selected support unchanged -/

@[expose] public section
noncomputable section
open Finset Equiv Filter
namespace Mott.Wind.Grid
set_option synthInstance.maxSize 2048

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal Lines
variable {D D' : Signal B}
variable {T V k₀ a₀ q₀ r₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable {F : Atlas B.Mark p N M H} {A : Point → Prop}
open Probe
variable {J₀ : Finset B.Mark} {j₀ : ↥J} {f₀ : ↥J → ℝ} {x₀ y₀ : Port p n m}
variable {g₀ u₀ z₀ : ℕ}
open Passage
variable {E : Point → Prop} {k₁ m₁ : ℕ} {C₀ D₀ : ℝ}
variable {Fs : Bridge.Index ℓ.b → Atlas B.Mark p N M H}
  {As Es : Bridge.Index ℓ.b → Point → Prop}
  {t₁ t₂ : Bridge.Index ℓ.b}
variable [NeZero (3*H)]

def rootedAt (D : Signal B) (a : Fin p) := D.repin (D.c,a)

def sheltered (D : Signal B) (ℓ : Layout H) (m : ℕ)
    (As Es : Bridge.Index ℓ.b → Point → Prop) :=
  Shell.clean ℓ (As 0) (Es 0) (rootLoc D ℓ 0) ∧
    ∀ t, Bridge.clearOf ℓ (As t) m (rootLoc D ℓ t) ∧ Bridge.clearOf ℓ (Es t) m (rootLoc D ℓ t)

omit [NeZero (3*H)] [Fintype τ] in
theorem of_root (hh : a ∈ roots D ℓ m₁ As Es) :
    (rootedAt D a).wire = D.wire ∧ sheltered (rootedAt D a) ℓ m₁ As Es := by
  classical
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hh
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨hr,hw,hc⟩ := (mem_filter.mp h).2
  have he (t) : rootLoc (rootedAt D (B.name s)) ℓ t = Plots.home H (Bridge.origin L ℓ t) s := by
    have h₀ : B.chart.site (rootedAt D (B.name s)).focus = s := B.name_site hr
    rw [rootLoc,Back.loc,h₀]; rfl
  exact ⟨identify (listed _ _) hw,by rwa [he],fun t => by rw [he]; exact Bridge.avoids h' t⟩

omit [NeZero (3*H)] [Fintype τ] in
theorem root_mem (hh : a ∈ roots D ℓ m₁ As Es) :
    rootPort n m a ∈ D.wire := by
  classical
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hh
  exact (mem_filter.mp (Finset.mem_sdiff.mp hs).1).2.2.1

end Mott.Wind.Grid
