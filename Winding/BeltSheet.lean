module

public import Winding.BeltSupply

/-! # The local winding drop on a strip, with the root changed after selecting the support -/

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

set_option maxHeartbeats 900000 in
theorem at_sheet (D : Signal B) (ha : (rootedAt D a).wire = D.wire) (hJ : chosen D α H ℓ.B ⊆ J) (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Patch B garden δ α D.aligned wh ℓ D.root D.c A)
    (hx : Safe H (8*ℓ.B) (intact ℓ A) x)
    (hy : Near (ℓ.B/3) x y) (hs : separation s (wrap L x+δ) ≤ 3*H)
    (hk : D.active (0,0) (B.name (wrap L x+δ))) (hk' : D.active (0,0) (B.name (wrap L y+δ))) :
    (Lines.read D.π (adjusted (rootedAt D a) J δ) (0,0) (B.name (wrap L x+δ)) - Lines.read D.π (adjusted (rootedAt D a) J δ) (0,0) (B.name (wrap L y+δ)))^2 ≤
      detourCost ℓ.B ℓ.a ^ 2 * supply (rootedAt D a) J H s := by
  classical
  let F := localAtlas B garden δ α D.aligned wh
  let X := parent H x
  have ht := hp.fit X hx.center
  have hg := ℓ.gap
  have hv' := ℓ.speed
  obtain ⟨u,hu,hux⟩ := venue_at ((mem_tiles garden.side).mpr
    (rfl : parent H x = X)) ht.sound.pad
  obtain ⟨v,hvy,hv⟩ := venue_near hu (X := X) (y := y) (R := ℓ.B/3) (by rwa [hux]) (by omega)
  have hm (w) (hw : separation u w ≤ 8*ℓ.B) : Near (8*ℓ.B) x (venue H X w) :=
    hux ▸ Interior_near (X := X) hu hw (by omega)
  let P : Finset (Port p N M) := {rootPort N M D.root}
  let W := (ball (8*ℓ.B) x).filter (F.dark P D.c 0)
  let V := univ.filter fun w => venue H X w ∈ W
  have hc : V.card+2 ≤ tolerance ℓ.K := by
    have hq : V.card ≤ W.card :=
      card_le_card_of_injOn (venue H X) (fun _ h' => (mem_filter.mp h').2) (venue_inj H X).injOn
    have hh : W.card ≤ 27*ℓ.K :=
      quiet_bound (by omega) garden.side (fun X h => (hp.fit X h).sparse) hx
    unfold tolerance
    omega
  have hℓ (w) (hw : separation u w ≤ 8*ℓ.B) :
      w ∈ V ↔ ¬D.active (0,0) (F.seats X w) := by
    simp only [V,W,mem_filter,mem_univ,true_and,mem_ball,hm w hw,D.section_iff ho]
    rfl
  have hf := D.seat_local (α := α) (hz _ hx.center.1) (by omega) (hp.shows X hx.center) u
    (s := s) (by rw [local_loc,hux]; exact hs)
  have he (v : Site (3*H)) : F.seats X v = B.name (wrap L (venue H X v)+δ) := rfl
  have h₁ : D.active (0,0) (F.seats X u) := by rw [he,hux]; exact hk
  have h₂ : D.active (0,0) (F.seats X v) := by rw [he,hvy]; exact hk'
  have hh := (supply_meter ha hJ s δ).detour (recorded.self D α H ℓ.B s) ho ht.sound.view F.clock hf (ht.sound.speed 0) ht.test
    (hu.mono (by omega)) (q := v) (by omega) h₁ h₂ hc hℓ
  have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (supply_nonneg _ _ _ _),he,he,hux,hvy] at hh'
  exact hh'

end Mott.Wind.Grid
