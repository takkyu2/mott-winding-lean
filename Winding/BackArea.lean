module

public import Winding.BackTrack

/-! # Reading a particle of a clean box in the observed calendar -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Back
set_option synthInstance.maxSize 512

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
variable {E : Point → Prop} {z : Point} {β : Type} {I : Finset β} {a₀ : β → Point} {w₀ : β → ℝ}

def span (ℓ : Layout H) (M : ℕ) := (M+1)*ℓ.B
def fits (ℓ : Layout H) (M : ℕ) := span ℓ M + 32*ℓ.B + 8 ≤ H

structure Area (D : Signal B) (F : Atlas B.Mark p N M H) (α : Stamp N M ≃ τ)
    (ℓ : Layout H) (δ : Site L) (A : Point → Prop)
    : Prop extends District D F α ℓ δ A where
  space : fits ℓ M
  regular : ∀ x, ℓ.useful A (parent H x) → B.Regular (wrap L x + δ)

def loc (B : Book τ L K n m p d) (H : ℕ) (δ : Site L) (v : Port p n m) :=
  parent H (coords (B.chart.site v-δ))

omit [Fintype τ] in
theorem area [NeZero (3*H)] {g : Garden H L} {w₁ : Point → τ → Chime (3*H)}
    (ho : Ordered B α) (hz : ℓ.zoned L) (ha : 0 < ℓ.a) (ht : fits ℓ M)
    (hf : ∀ X, ℓ.useful A X → (localAtlas B g δ α D.aligned w₁).Sound ℓ.B X)
    (hw : ∀ X, ℓ.useful A X → B.Shows (sceneAt g δ X) (w₁ X)) :
    Area D (localAtlas B g δ α D.aligned w₁) α ℓ δ A :=
  ⟨district ho hz ha hf hw,ht,fun _ h => (hw _ h).1 _ (local_window (hz _ h.1))⟩

namespace Area
variable (h₀ : Area D F α ℓ δ A)
include h₀

omit [Fintype τ] in
theorem watch (hX : ℓ.useful A X) :
    Watch D α H ℓ.B δ (Lines.origin H δ X) (F.seats X) (F.time X) (F.pick X) :=
  ⟨h₀.order,h₀.names _ hX,h₀.machine ▸ (h₀.sound _ hX).view,(h₀.sound _ hX).speed⟩

omit [Fintype τ] in
theorem seat (hv : B.chart.site v = s)
    (hx : Shell.closeReady ℓ A (parent H (coords (s-δ)))) :
    let x := coords (s-δ)
    ∃ u : Site (3*H), Interior u (span ℓ M+3) ∧
      Near 1 x (venue H (parent H x) u) ∧ markPort D.π v.1 (F.seats (parent H x) u) = v := by
  intro x
  have hh := h₀.space
  have hb := ℓ.speed
  unfold fits at hh
  have hx' : ℓ.useful A (parent H x) := hx _ (.refl _ _)
  have hc := (center_pad (h₀.zone _ hx'.1) ℓ.width).mono (by omega : 1 ≤ H)
  have hr (t) (ht : separation s t ≤ 1) : B.Regular t := by
    have hf := h₀.regular _ (hx _ (close_box ℓ.width (separated_local hc ht) (by omega)))
    rwa [wrap_coords,sub_add_cancel] at hf
  obtain ⟨t,ht,he⟩ := active_name D.aligned hv hr
  obtain ⟨p,hp,hpx⟩ := venue_at ((mem_tiles ℓ.width).mpr
    (rfl : parent H x = parent H x)) (h₀.sound _ hx').pad
  have hn : Near 1 x (coords (t-δ)) := separated_local hc ht
  obtain ⟨q,hq,hs⟩ := venue_near hp (X := parent H x) (y := coords (t-δ))
    (R := 1) (by rwa [hpx]) (by omega)
  refine ⟨q,hp.shift (by omega),by rwa [hq],?_⟩
  rw [Atlas.seats,Function.comp_apply,h₀.name,hq,wrap_coords,sub_add_cancel]
  exact he

end Area

end Mott.Wind.Back
