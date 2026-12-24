module

public import Winding.CertChart

/-! # A strict majority of candidates, chosen independently of the coordinate chart -/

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


abbrev Samples (ℓ : Layout H) := Fin (54*ℓ.K+1)

def sample (ℓ : Layout H) (s : Site L) (i : Samples ℓ) :=
  s + wrap L (fun _ => i.val)

def votes (ℓ : Layout H) (s : Site L) :=
  univ.filter fun i : Samples ℓ => D.usable (sample ℓ s i) ∧ around (ℓ.B/16) s (sample ℓ s i)

def readingAt (ℓ : Layout H) (s : Site L) (i : Samples ℓ) (ω : Test B) :=
  (D.repin ω).value (sample ℓ s i) - chartJump (ℓ.B/16) D.axis s (sample ℓ s i)

variable {e e' : Samples ℓ}

theorem readingAt_lift (he : e ∈ D.votes ℓ s) (hs : cushioned (ℓ.B/16) δ s)
    (hl : 2*(ℓ.B/16) < L) (ω : Test B) :
    D.readingAt ℓ s e ω - gauge D.axis δ s =
      D.origin δ (B.name (sample ℓ s e)) ω := by
  obtain ⟨hu,ha⟩ := (mem_filter.mp he).2
  rw [readingAt,chartJump_sub (ha.lift hs) hl,origin,reading,(D.repin ω).start hu.1]
  change _ = _ - gauge D.axis δ _
  ring

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {A : Point → Prop}

omit [Fintype τ] in
theorem votes_many (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Checks B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (8*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ A X) (coords (s-δ))) :
    Fintype.card (Samples ℓ) < 2 * (D.votes ℓ s).card := by
  let F := localAtlas B g δ α D.aligned w
  let x := coords (s-δ)
  have hr := ℓ.room
  have hg := ℓ.gap
  have hq := quiet_bound (F := F) (by omega : 8*ℓ.B ≤ H) g.side
    (fun X h => (hp.fit X h).sparse) hx
  let f : Samples ℓ → Point := fun i j => x j + i.val
  have hi : Function.Injective f := fun i j he => Fin.ext (Nat.add_left_cancel (congrFun he 0))
  have hn (i : Samples ℓ) : Near (ℓ.B/16) x (f i) := by
    intro j; unfold f; omega
  let P : Finset (Port p N M) := {rootPort N M D.root}
  have hs : (univ \ D.votes ℓ s).image f ⊆ (ball (8*ℓ.B) x).filter (F.dark P D.c 0) := by
    intro y hy
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
    have hy := (hn i).mono (by omega : ℓ.B/16 ≤ 8*ℓ.B)
    have hk := hx _ hy
    have hz' := hz _ hk.1
    have he : sample ℓ s i = wrap L (f i)+δ := by
      rw [show wrap L (f i) = wrap L x + wrap L (fun _ => i.val) from wrap_plus _ _,
        show wrap L x = s-δ from wrap_coords _,add_right_comm,sub_add_cancel]
      rfl
    refine mem_filter.mpr ⟨mem_ball.mpr hy,fun h => (mem_sdiff.mp hi').2 ?_⟩
    apply mem_filter.mpr
    rw [he]
    refine ⟨mem_univ _,⟨(hp.shows _ hk).1 _ (local_window hz'),(D.section_iff ho _).mpr h⟩,?_⟩
    apply close_around (δ := δ)
    rw [add_sub_cancel_right,coords_wrap (fun j => by have := hz'.inner g.side j; omega)]
    exact hn i
  have hl := (card_le_card hs).trans hq
  rw [card_image_of_injective _ hi,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hl
  rw [Fintype.card_fin]
  omega

end Signal
end Mott.Wind
