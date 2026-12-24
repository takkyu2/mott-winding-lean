module

public import Mott.Bright
public import Mott.Trail

/-! # Testing a compressed circuit against a cut of physical space -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

variable {ε q δ : ℝ}

variable {V : Finset Point}

variable {z₀ : Port p N M}

variable [Fintype ι] (I : Current (pulse z₀) F.machine P c)
  {h : ℝ}

variable {O : Point → Prop}


def Fence (F : Atlas ι p N M H) (A O : Point → Prop) :=
  ∀ Q : Point → Prop, (∀ x, Q x → O x) →
    (∀ x y, Q x → ¬ Q y → Near 1 x y → Safe H H A x) →
    ∀ z v, F.machine.Leads z v → Q (F.loc z) → ¬ Q (F.loc v) →
      z.2 = F.name (F.loc z) ∧ Near 1 (F.loc z) (F.loc v)

def allowed (F : Atlas ι p N M H) (I : Current Y F.machine P c) (G : ℕ → Point → Prop)
    (h : ℝ) (x : Point) := Safe H H (G 0) x → F.bright I h x

theorem Fence.trail (hg : F.Fence A O) (ha : ∀ X, G 0 X → A X)
    (hx : ∀ y, Near R (F.loc z₀) y → O y)
    (hy : ¬Near R (F.loc z₀) (F.loc v))
    (hp : F.machine.High P I.outflow h v z₀) :
    ∃ w, Trail (F.allowed I G h) (F.loc z₀) w ∧ ¬Near R (F.loc z₀) w := by
  let Q := Trail (F.allowed I G h) (F.loc z₀)
  by_contra! hn
  have ht : ∀ x, Q x → O x := fun x h' => hx x (hn x h')
  have hw (x y) (h₁ : Q x) (h₂ : ¬ Q y) (he : Near 1 x y) : Safe H H A x := by
    by_contra hu
    exact h₂ (h₁.step (fun hs => (hu (fun z hz => ha _ (hs z hz))).elim) he)
  have hs (z u) (hl : F.machine.Leads z u) (hd : h ≤ I.outflow z)
      (hz : Q (F.loc z)) : Q (F.loc u) := by
    by_contra hu
    obtain ⟨he,hv⟩ := hg Q ht hw z u hl hz hu
    exact hu (hz.step (fun _ => ⟨z,he,hd⟩) hv)
  have hc (z) (hp' : F.machine.High P I.outflow h v z) (hz : Q (F.loc z)) :
      Q (F.loc v) := by
    induction hp' with
    | last hd hl => exact hs _ _ hl hd hz
    | step hd hl _ _ ih => exact ih (hs _ _ hl hd hz)
  exact hy (hn _ (hc _ hp .start))

end Atlas
end Mott
