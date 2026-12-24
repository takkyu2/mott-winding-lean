module

public import Mott.Descent

/-! # A safe visit at every scale -/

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


theorem Layered.visit (hg : Layered b d G) (hb : 1024 ≤ b) (hh : 0 < H)
    (hA : ∀ u, A u → Safe H H (G 0) u → ∃ v, Near (H-1) u v ∧ Q v)
    (hk : k ≤ d) (h : Trail A x y) (hn : ¬Near (2*(H*b^k)) x y)
    (hy : Safe (H*b^k) (2*(H*b^k)) (G k) y) :
    ∃ v, Near (H*b^k) y v ∧ Q v := by
  induction k generalizing y with
  | zero =>
    simp only [pow_zero,mul_one] at hy hn ⊢
    obtain ⟨u,hu,ha⟩ := h.before (by rintro rfl; exact hn (Near.refl _ _))
    obtain ⟨v,hv,hq⟩ := hA u ha (hy.shift hu (by omega))
    exact ⟨v,(hu.trans hv).mono (by omega),hq⟩
  | succ k ih =>
    rw [pow_succ,← mul_assoc H] at hy hn ⊢
    have hp : 0 < b := by omega
    have ht : 1024*(H*b^k) ≤ H*b^k*b := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
    obtain ⟨u,hu,he,hg'⟩ := hg.descend hk (by positivity) hb h hn hy
    obtain ⟨v,hv,hq⟩ := ih (by omega) hu
      (fun hz => hn ((hz.trans he.symm).mono (by omega))) hg'
    exact ⟨v,(he.trans hv).mono (by omega),hq⟩

end BoxGrid
end Mott
