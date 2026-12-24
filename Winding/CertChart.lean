module

public import Winding.CertDetour
public import Winding.LocalEdge

/-! # Certified comparison in one clean chart -/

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

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}


variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {A : Point → Prop}

structure Checks (B : Book τ L K n m p d) (g : Garden H L) (δ : Site L)
    (α : Stamp N M ≃ τ) {π : Reel p n m} (ha : B.Aligned π) (w : Point → τ → Chime (3*H))
    (ℓ : Layout H) (r : Fin p) (c : Toss B.Mark) (A : Point → Prop) : Prop where
  fit : ∀ X, X ∈ ℓ.blocks ∧ A X → (localAtlas B g δ α ha w).FitRow
    ℓ.B ℓ.K ℓ.a {rootPort N M r} c 0 X
  shows : ∀ X, X ∈ ℓ.blocks ∧ A X → B.Shows (sceneAt g δ X) (w X)

def fare (ℓ : Layout H) := Cert.price ℓ.B ℓ.a (2*ℓ.B+2)

theorem chart_rep (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Checks B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (8*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ A X) x)
    (hy : Near (ℓ.B/3) x y) (hs : separation s (wrap L x+δ) ≤ 3*H)
    (hk : D.active (0,0) (B.name (wrap L x+δ))) (hk' : D.active (0,0) (B.name (wrap L y+δ))) :
    D.family α H ℓ.B s (fare ℓ) (D.origin δ (B.name (wrap L x+δ)))
      (D.origin δ (B.name (wrap L y+δ))) := by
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
  have hh := D.detour_rep ho ht.sound.view F.clock hf (ht.sound.speed 0) ht.test
    (hu.mono (by omega)) (q := v) (by omega) h₁ h₂ hc hℓ
  change D.family α H ℓ.B s (fare ℓ) (D.origin δ (F.seats X u)) (D.origin δ (F.seats X v)) at hh
  rwa [he,he,hux,hvy] at hh

end Signal
end Mott.Wind
