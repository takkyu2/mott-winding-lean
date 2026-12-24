module

public import Mott.Clearing
public import Mott.Radii

/-! # Charging one value per radial shell -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}

variable {A : Point → Prop}

variable {G : ℕ → Point → Prop} {Q : Point → Prop} {w : Point}


def span (D m : ℕ) := 4*D*(m+1)

theorem Layered.marks (hg : Layered b d G) (hb : 1024 ≤ b) (hh : 0 < H)
    (hA : ∀ u, A u → Safe H H (G 0) u → ∃ v, Near (H-1) u v ∧ Q v)
    (hk : k ≤ d) (h : Trail A x y)
    (hn : ¬Near (span (H*b^k) m) x y)
    (hx : Safe (H*b^k) (span (H*b^k) m) (G k) x) :
    ∃ f : Fin m → Point, (∀ i, Q (f i)) ∧
      ∀ i j, i ≠ j → ¬Near (H*b^k) (f i) (f j) := by
  let D := H*b^k
  have hp : 0 < b := by omega
  have hd : 0 < D := by unfold D; positivity
  have ht (i : Fin m) : 4*D*(i.val+1)+1+2*D ≤ span D m := by
    have : 4*D*(i.val+1) ≤ 4*D*m := Nat.mul_le_mul_left (4*D) i.isLt
    rw [span,Nat.mul_succ _ m]
    omega
  have hu (i : Fin m) := h.out (R := 4*D*(i.val+1))
    (fun he => hn (he.mono (by have := ht i; change _ ≤ span D m; omega)))
  choose u hu he using hu
  have hv (i : Fin m) : ¬ Near (2*D) x (u i) := by
    intro hn'
    apply (he i).2
    apply hn'.mono
    rw [Nat.mul_succ]
    omega
  have ha (i : Fin m) := hg.visit hb hh hA hk (hu i) (hv i) (hx.shift (he i).1 (ht i))
  choose f hf hq using ha
  refine ⟨f,hq,fun i j hij => ?_⟩
  exact (he i).separate (he j) (fun h => hij (Fin.ext (Nat.succ.inj h)))
    (by omega : D+D+D < 4*D) (hf i) (hf j)

end BoxGrid
end Mott
