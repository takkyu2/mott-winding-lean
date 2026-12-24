module

public import Winding.InChart

/-! # Local comparison for the periodically extended voltage -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}


def increment (i : Axis) (U : Site L → ℝ) (s t : Site L) :=
  U s - U t + seam i s t

def controlsEdges (i : Axis) (U b : Site L → ℝ) (s : Site L) :=
  ∀ t, separation s t ≤ 1 → (increment i U s t)^2 ≤ b s

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {A : Point → Prop}

def volt (ℓ : Layout H) := D.extend (ℓ.B/16)
def budget (ℓ : Layout H) (s : Site L) := travelCost ℓ.B ℓ.a * D.tab H s

omit [NeZero (3*H)] in
theorem budget_pos (ℓ : Layout H) (s : Site L) : 0 ≤ D.budget ℓ s :=
  mul_nonneg (travelCost_nonneg _ _) (D.tab_pos _ _)

omit [NeZero (3*H)] in
theorem budget_sum (ℓ : Layout H) :
    ∑ s, D.budget ℓ s ≤ travelCost ℓ.B ℓ.a * vicinityVolume H * D.loss := by
  unfold budget
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.tab_sum _) (travelCost_nonneg _ _)

theorem local_edge (ho : Ordered B α) (hz : ℓ.zoned L)
    (hp : Patch B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (10*ℓ.B) (intact ℓ A) (coords (s-δ))) :
    controlsEdges D.axis (D.volt ℓ) (D.budget ℓ) s := by
  intro t ht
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
  have hf := D.available ho hz hp (s := s) (fun y h => hx _ (h.mono (by omega)))
  have hj := D.available ho hz hp hy
  have hs := (D.pick_ok hf).2.lift (h₁.mono hr)
  have hs' := (D.pick_ok hj).2.lift (h₂.mono hr)
  have hk := (D.pick_ok hf).1.2
  have hk' := (D.pick_ok hj).1.2
  have hm := hx.shift hs (by unfold R; omega : R + 8*ℓ.B ≤ 10*ℓ.B)
  have hd := ((hs.symm.trans hn).trans hs').mono (by unfold R; omega : R+1+R ≤ ℓ.B/3)
  have he : increment D.axis (D.volt ℓ) s t =
      D.reading δ (0,0) (B.name (D.pick R s)) - D.reading δ (0,0) (B.name (D.pick R t)) := by
    rw [increment,seam_sub hn B.large,← D.pick_lift hf (h₁.mono hr) hr',
      ← D.pick_lift hj (h₂.mono hr) hr',volt]
    ring
  rw [he]
  have hd' : separation s (D.pick R s) ≤ 3*H :=
    (D.pick_ok hf).2.length.trans (Nat.mul_le_mul_left _ hr)
  have hc := D.in_chart ho hz hp hm hd (s := s)
    (by rwa [wrap_coords,sub_add_cancel]) (by rwa [wrap_coords,sub_add_cancel])
    (by rwa [wrap_coords,sub_add_cancel])
  rw [wrap_coords,sub_add_cancel,wrap_coords,sub_add_cancel] at hc
  exact hc

end Signal
end Mott.Wind
