module

public import Winding.BridgeOverlap

/-! # Any clean block contains a time-zero wire, simultaneously positioned in overlapping charts -/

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

namespace ChartData
variable (G : ChartData D F α ℓ δ A E J g₀ u₀ z₀) [NeZero (3*H)]
include G

omit [NeZero (3*H)] in
theorem occupied_site (hx : Shell.clean ℓ A E X) :
    ∃ y ∈ tiles H X, B.Regular (wrap L y + δ) ∧ rootPort n m (B.name (wrap L y + δ)) ∈ D.wire := by
  let x : Point := fun j => X j * H + 12*ℓ.B
  have ht (y) (hy : Near (12*ℓ.B) x y) : y ∈ tiles H X := by
    apply cube_mem.mpr
    intro j
    have := hy j
    have := ℓ.gap
    unfold x at *
    omega
  have hs : Safe H (12*ℓ.B) (Lines.surface ℓ A E) x := by
    intro y hy
    rw [(mem_tiles ℓ.width).mp (ht y hy)]
    exact useful_iff.mpr ⟨hx.1 _ (.refl _ _),hx.2 _ (.refl _ _)⟩
  obtain ⟨y,hy,hm⟩ := G.toDistrict.nearby G.records hs
  have hh := ht y (hy.mono (by omega))
  have hr := G.regular y (by rw [(mem_tiles ℓ.width).mp hh]; exact hx.1 _ (.refl _ _))
  refine ⟨y,hh,hr,?_⟩
  unfold Lines.member Signal.active at hm
  rw [G.name,mark_zero] at hm
  exact hm

omit [NeZero (3*H)] in
theorem occupant (hx : Shell.clean ℓ A E X) :
    ∃ v ∈ D.wire, ∃ y ∈ tiles H X, B.chart.site v = wrap L y + δ := by
  obtain ⟨y,hy,hr,hm⟩ := G.occupied_site hx
  exact ⟨_,hm,y,hy,B.name_site hr⟩

omit [NeZero (3*H)] in
theorem locate (hx : Shell.clean ℓ A E X) (hy : y ∈ tiles H X)
    (hv : B.chart.site v = wrap L y + δ) : Back.loc B H δ v = X := by
  have hh := (mem_tiles ℓ.width).mp hy
  have hp : y ∈ ℓ.plot := Layout.plot_bottom.mpr (by rw [hh]; exact (hx.1 _ (.refl _ _)).1)
  rw [Back.loc,hv,add_sub_cancel_right,G.zone.unwrap hp,hh]

variable {F' : Atlas B.Mark p N M H} {A' E' : Point → Prop} {δ' : Site L}
omit [NeZero (3*H)] in
theorem shared_clean
    (G' : ChartData D F' α ℓ δ' A' E' J g₀ u₀ z₀)
    (hi : δ' = δ + offset L i (stepSize ℓ))
    (ha : calm ℓ A) (he : calm ℓ E) (ha' : calm ℓ A') (he' : calm ℓ E') :
    ∃ v ∈ D.wire, Shell.clean ℓ A E (Back.loc B H δ v) ∧
      Shell.clean ℓ A' E' (Back.loc B H δ' v) := by
  obtain ⟨X,hX,hX'⟩ := Bridge.overlap G.climb G.base ha he ha' he' le_rfl i
  obtain ⟨v,hv,y,hy,h⟩ := G'.occupant hX'
  have hv' : B.chart.site v = wrap L (shift i (stepSize ℓ) y) + δ := by
    rw [h,hi,wrap_shift]; abel
  exact ⟨v,hv,(G.locate hX (shift_tile hy i) hv').symm ▸ hX,(G'.locate hX' hy h).symm ▸ hX'⟩

end ChartData

end Mott.Wind.Grid
