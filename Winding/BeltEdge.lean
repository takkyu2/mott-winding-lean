module

public import Winding.BeltSheet

/-! # Extending the recentered voltage periodically to pick up the winding -/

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
variable [NeZero (3*H)] {garden : Garden H L}
  {wh : Point → τ → Chime (3*H)}

def extension (D : Signal B) (J : Finset B.Mark) (a : Fin p) (R : ℕ) (s : Site L) :=
  readAt (rootedAt D a) J (rootPort n m (B.name (D.pick R s))) -
    chartJump R D.axis s (D.pick R s)

def expenseAt (D : Signal B) (J : Finset B.Mark) (a : Fin p) (ℓ : Layout H) (s : Site L) :=
  detourCost ℓ.B ℓ.a ^ 2 * supply (rootedAt D a) J H s

omit [NeZero (3*H)] [Fintype τ] [NeZero L] in
theorem reading_zero (D : Signal B) (J : Finset B.Mark) (a : Fin p) (δ : Site L)
    (hs : B.Regular s) :
    Lines.read D.π (adjusted (rootedAt D a) J δ) (0,0) (B.name s) =
      readAt (rootedAt D a) J (rootPort n m (B.name s)) - gauge D.axis δ s := by
  have hh : B.chart.site (rootPort n m (B.name s)) = s := B.name_site hs
  have he : B.chart.dest (rootPort n m (B.name s)) = s :=
    (B.idle_dest (by rw [hh]; exact B.quiet_zero hs)).trans hh
  rw [Lines.read,mark_zero,← show rootPort n m (B.name s) = sectionAt (0,0) (B.name s) from rfl,
    adjusted,he]
  rfl

omit [NeZero (3*H)] [Fintype τ] in
theorem extension_lift (D : Signal B) (J : Finset B.Mark) (a : Fin p)
    (hf : D.found R s) (hs : cushioned R δ s) (hl : 2*R < L) :
    extension D J a R s - gauge D.axis δ s =
      Lines.read D.π (adjusted (rootedAt D a) J δ) (0,0) (B.name (D.pick R s)) := by
  obtain ⟨hu,ht⟩ := D.pick_ok hf
  rw [extension,chartJump_sub (ht.lift hs) hl,reading_zero D J a δ hu.1]
  ring

set_option maxHeartbeats 1000000 in
theorem edge_control (D : Signal B) (ha : (rootedAt D a).wire = D.wire) (hJ : chosen D α H ℓ.B ⊆ J) (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Patch B garden δ α D.aligned wh ℓ D.root D.c A)
    (hx : Safe H (10*ℓ.B) (intact ℓ A) (coords (s-δ))) :
    controlsEdges D.axis (extension D J a (ℓ.B/16)) (expenseAt D J a ℓ) s := by
  intro t ht
  have hh := ℓ.gap
  have hg := ℓ.speed
  have hL := garden.fits
  have h₁ := center_pad (hz _ hx.center.1) garden.side
  have hn := separated_local (h₁.mono (by omega)) ht
  have hy := hx.shift hn (by omega : 1 + 8*ℓ.B ≤ 10*ℓ.B)
  have h₂ := center_pad (hz _ hy.center.1) garden.side
  let R := ℓ.B/16
  have hr : R ≤ H := by unfold R; omega
  have hr' : 2*R < L := by unfold R; omega
  have hf := D.available ho hz hp (s := s) (fun y h => hx _ (h.mono (by omega)))
  have hj := D.available ho hz hp hy
  have hs := (D.pick_ok hf).2.lift (h₁.mono hr)
  have hs' := (D.pick_ok hj).2.lift (h₂.mono hr)
  have hk := (D.pick_ok hf).1.2
  have hk' := (D.pick_ok hj).1.2
  have hm := hx.shift hs (by unfold R; omega : R + 8*ℓ.B ≤ 10*ℓ.B)
  have hd := ((hs.symm.trans hn).trans hs').mono (by unfold R; omega : R+1+R ≤ ℓ.B/3)
  have he : increment D.axis (extension D J a (ℓ.B/16)) s t =
      Lines.read D.π (adjusted (rootedAt D a) J δ) (0,0) (B.name (D.pick R s)) - Lines.read D.π (adjusted (rootedAt D a) J δ) (0,0) (B.name (D.pick R t)) := by
    rw [increment,seam_sub hn B.large,← extension_lift D J a hf (h₁.mono hr) hr',
      ← extension_lift D J a hj (h₂.mono hr) hr']
    ring
  rw [he]
  have hd' : separation s (D.pick R s) ≤ 3*H :=
    (D.pick_ok hf).2.length.trans (Nat.mul_le_mul_left _ hr)
  have hc := at_sheet D ha hJ ho hz hp hm hd (s := s)
    (by rwa [wrap_coords,sub_add_cancel]) (by rwa [wrap_coords,sub_add_cancel])
    (by rwa [wrap_coords,sub_add_cancel])
  rw [wrap_coords,sub_add_cancel,wrap_coords,sub_add_cancel] at hc
  exact hc

end Mott.Wind.Grid
