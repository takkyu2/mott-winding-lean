module

public import Winding.LineJoin

/-! # A monotone test on a bounded number of microscopic wires -/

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
variable {F : Atlas B.Mark p N M H} {y' z : Point} {A : Point → Prop}

def origin (H : ℕ) (δ : Site L) (X : Point) := wrap L (corner H X) + δ

omit [NeZero L] in
theorem corner_near (hh : 0 < H) (x : Point) : Near H (corner H (parent H x)) x := by
  intro i
  have := parent_cell hh x i
  unfold BoxGrid.corner
  omega

theorem from_origin (hz : ℓ.zoned L) (hx : parent H x ∈ ℓ.blocks) (δ : Site L) :
    separation (origin H δ (parent H x)) (wrap L x+δ) ≤ 3*H := by
  apply around.length
  apply close_around (δ := δ)
  rw [origin,add_sub_cancel_right,add_sub_cancel_right,hz.unwrap,hz.unwrap]
  · exact corner_near ℓ.width x
  · exact Layout.plot_bottom.mpr hx
  apply Layout.plot_bottom.mpr
  rw [parent_corner ℓ.width]
  exact hx

def check (D : Signal B) (F : Atlas B.Mark p N M H) (α : Stamp N M ≃ τ)
    (ℓ : Layout H) (δ : Site L) (A : Point → Prop) (U : Finset (Port p n m)) (X : Point) :=
  ∃ ω : Test B, Star.test F ℓ (ℓ.useful A) {rootPort N M ω.2} ω.1 X ∧
    recorded (D.repin ω) α H ℓ.B (origin H δ X) U

def localSet (D : Signal B) (α : Stamp N M ≃ τ) (ℓ : Layout H) (δ : Site L) (X : Point) :=
  D.key α H ℓ.B (origin H δ X)

theorem restrict_check (h : check D F α ℓ δ A U X) {U' : Finset (Port p n m)}
    (hh : U ∩ localSet D α ℓ δ X ⊆ U') : check D F α ℓ δ A U' X := by
  obtain ⟨ω,hp,hr⟩ := h
  exact ⟨ω,hp,fun v hv => hh (mem_inter.mpr ⟨hr hv,(mem_inter.mp hv).2⟩)⟩

theorem certify (h : Star.test F ℓ (ℓ.useful A) {rootPort N M D.root} D.c X) :
    check D F α ℓ δ A D.wire X :=
  ⟨(D.c,D.root),h,recorded.self _ _ _ _ _⟩

structure District (D : Signal B) (F : Atlas B.Mark p N M H) (α : Stamp N M ≃ τ)
    (ℓ : Layout H) (δ : Site L) (A : Point → Prop) : Prop where
  order : Ordered B α
  zone : ℓ.zoned L
  exponent : 0 < ℓ.a
  machine : F.machine = D.board α
  name : ∀ x, F.name x = B.name (wrap L x+δ)
  sound : ∀ X, ℓ.useful A X → F.Sound ℓ.B X
  names : ∀ X, ℓ.useful A X → ∀ q, Interior q 2 →
    localName (B := B) H δ (origin H δ X) (F.seats X q)

variable [NeZero (3*H)]

omit [Fintype τ] in
theorem district {g : Garden H L} {w₀ : Point → τ → Chime (3*H)}
    (ho : Ordered B α) (hz : ℓ.zoned L) (ha : 0 < ℓ.a)
    (hf : ∀ X, ℓ.useful A X → (localAtlas B g δ α D.aligned w₀).Sound ℓ.B X)
    (hw : ∀ X, ℓ.useful A X → B.Shows (sceneAt g δ X) (w₀ X)) :
    District D (localAtlas B g δ α D.aligned w₀) α ℓ δ A := by
  refine ⟨ho,hz,ha,rfl,fun _ => rfl,hf,?_⟩
  intro X hX
  have ht := ℓ.speed
  have hg := ℓ.gap
  obtain ⟨u,_,he⟩ := venue_at ((mem_tiles g.side).mpr (parent_corner ℓ.width X)) (hf X hX).pad
  exact D.seat_local (α := α) (hz _ hX.1) (by omega) (hw X hX) u
    (s := origin H δ X) (by rw [origin,local_loc,he,sep_self]; omega)

end Mott.Wind.Lines
