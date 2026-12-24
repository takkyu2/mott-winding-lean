module

public import Winding.CertVotes

/-! # Comparing all votes at neighbouring sites in a common coordinate chart -/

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

variable {e e' : Samples ℓ}

def offsetAt (ℓ : Layout H) (s t : Site L) (e : Samples ℓ) (ω : Test B) :=
  D.readingAt ℓ s e ω + seam D.axis s t

theorem votes_rep (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Checks B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (10*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ A X) (coords (s-δ))) (ht : separation s t ≤ 1)
    (he : e ∈ D.votes ℓ s) (he' : e' ∈ D.votes ℓ t) :
    D.family α H ℓ.B s (fare ℓ) (D.offsetAt ℓ s t e) (D.readingAt ℓ t e') := by
  have hh := ℓ.gap
  have hg := ℓ.speed
  have hL := g.fits
  have h₁ := center_pad (hz _ hx.center.1) g.side
  have hn := separated_local (h₁.mono (by omega)) ht
  have hy := hx.shift hn (by omega : 1 + 8*ℓ.B ≤ 10*ℓ.B)
  have h₂ := center_pad (hz _ hy.center.1) g.side
  let R := ℓ.B/16
  have hr : R ≤ H := by unfold R; omega
  have hr' : 2*R < L := by unfold R; omega
  obtain ⟨⟨_,hk⟩,hf⟩ := (mem_filter.mp he).2
  obtain ⟨⟨_,hk'⟩,hj⟩ := (mem_filter.mp he').2
  have hs := hf.lift (h₁.mono hr)
  have hs' := hj.lift (h₂.mono hr)
  have hm := hx.shift hs (by unfold R; omega : R + 8*ℓ.B ≤ 10*ℓ.B)
  have hd := ((hs.symm.trans hn).trans hs').mono (by unfold R; omega : R+1+R ≤ ℓ.B/3)
  have hd' : separation s (sample ℓ s e) ≤ 3*H := hf.length.trans (Nat.mul_le_mul_left _ hr)
  have hc := D.chart_rep ho hz hp hm hd (s := s)
    (by rwa [wrap_coords,sub_add_cancel]) (by rwa [wrap_coords,sub_add_cancel])
    (by rwa [wrap_coords,sub_add_cancel])
  rw [wrap_coords,sub_add_cancel,wrap_coords,sub_add_cancel] at hc
  apply hc.rewrite
  intro ω _
  rw [offsetAt,seam_sub hn B.large,← D.readingAt_lift he (h₁.mono hr) hr',
    ← D.readingAt_lift he' (h₂.mono hr) hr']
  ring

theorem within_rep (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Checks B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (10*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ A X) (coords (s-δ)))
    (he : e ∈ D.votes ℓ s) (he' : e' ∈ D.votes ℓ s) :
    D.family α H ℓ.B s (fare ℓ) (D.readingAt ℓ s e) (D.readingAt ℓ s e') := by
  exact (D.votes_rep ho hz hp hx (by simp) he he').rewrite fun ω _ => by simp [offsetAt,seam]

end Signal
end Mott.Wind
