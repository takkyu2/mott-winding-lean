module

public import Winding.PickSite

/-! # Comparing two time-zero labels in one chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {A : Point → Prop}

omit [Fintype τ] in
theorem seat_local (hz : Zone H L X) (hg : 2 ≤ H)
    (hw : B.Shows (sceneAt g δ X) (w X))
    (u : Site (3*H)) (hs : separation s ((sceneAt g δ X).loc u) ≤ 3*H)
    (v : Site (3*H)) (hv : Interior v 2) :
    localName (B := B) H δ s ((localAtlas B g δ α D.aligned w).seats X v) := by
  rw [local_seats]
  refine ⟨(sceneAt g δ X).loc v,hw.1 _ ((sceneAt g δ X).at_window (hv.mono (by omega))),
    (gauge_flat hz _ _ _).mono hg,rfl,?_⟩
  have hn : Near (3*H) (venue H X u) (venue H X v) := by
    intro j; unfold venue; omega
  have hh : around (3*H) ((sceneAt g δ X).loc u) ((sceneAt g δ X).loc v) :=
    close_around (δ := δ) (by rw [local_flat hz,local_flat hz]; exact hn)
  have he := (sep_triangle _ _ _).trans (Nat.add_le_add hs hh.length)
  omega

theorem in_chart (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Patch B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (8*ℓ.B) (intact ℓ A) x)
    (hy : Near (ℓ.B/3) x y) (hs : separation s (wrap L x+δ) ≤ 3*H)
    (hk : D.active (0,0) (B.name (wrap L x+δ))) (hk' : D.active (0,0) (B.name (wrap L y+δ))) :
    (D.reading δ (0,0) (B.name (wrap L x+δ)) - D.reading δ (0,0) (B.name (wrap L y+δ)))^2 ≤
      travelCost ℓ.B ℓ.a * D.tab H s := by
  let F := localAtlas B g δ α D.aligned w
  let X := parent H x
  have ht := hp.fit X hx.center
  have hg := ℓ.gap
  have hv' := ℓ.speed
  obtain ⟨u,hu,hux⟩ := venue_at ((mem_tiles g.side).mpr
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
      quiet_bound (by omega) g.side (fun X h => (hp.fit X h).sparse) hx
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
  have hh := D.detour ho ht.sound.view F.clock hf (ht.sound.speed 0) ht.test
    (hu.mono (by omega)) (q := v) (by omega) h₁ h₂ hc hℓ
  change (D.reading δ (0,0) (F.seats X u) - D.reading δ (0,0) (F.seats X v))^2 ≤ _ at hh
  rwa [he,he,hux,hvy] at hh

end Signal
end Mott.Wind
