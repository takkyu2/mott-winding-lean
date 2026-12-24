module

public import Mott.Garland
public import Mott.Fence

/-! # Pointwise bound on a single absorption at a remote pin -/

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


structure Bands (ℓ : Layout H) (k m : ℕ) : Prop where
  height : k ≤ ℓ.n
  width : 1024 ≤ ℓ.b
  pad : 33*ℓ.B ≤ H
  size : m ≤ ℓ.capacity
  rate : 4^k*(m:ℝ) ≤ (ℓ.σ^k)^2

def radius (ℓ : Layout H) (k m : ℕ) := BoxGrid.span (H*ℓ.b^k) m

theorem Ground.radial (hg : F.Ground ℓ (pulse z₀) P c G)
    (hG : ∀ X, G 0 X → ℓ.trace G X)
    (ht : F.Fence A O) (ha : ∀ X, G 0 X → A X)
    (hb : Bands ℓ k m)
    (hx : ∀ y, Near (radius ℓ k m) (F.loc z₀) y → O y)
    (hs : Safe (H*ℓ.b^k) (radius ℓ k m) (G k) (F.loc z₀))
    (hy : ¬Near (radius ℓ k m) (F.loc z₀) (F.loc v))
    (hp : 0 < h) (hv : F.machine.High P I.outflow h v z₀) :
    m*h^2 ≤ ℓ.cost*2 := by
  obtain ⟨w,hw,hn⟩ := ht.trail I ha hx hy hv
  have hA (u) (hu : F.allowed I G h u) (hq : Safe H H (G 0) u) :
      ∃ v, Near (H-1) u v ∧ lit ℓ I G h v := by
    have hm := hb.pad
    obtain ⟨v,hv,hq'⟩ := hg.light I hG hp
      (hq.shift (Near.refl 0 u) (by omega)) (hu hq)
    exact ⟨v,hv.mono (by have := ℓ.speed; omega),hq'⟩
  obtain ⟨f,hf,hf'⟩ := hg.layers.marks hb.width ℓ.width hA (hb.height.trans ℓ.height) hw hn hs
  have hl : ℓ.light 1 univ (parent H ∘ f) :=
    spaced_sparse ℓ.width ℓ.base_pos ℓ.growth hb.rate hf'
  have hc : ((univ : Finset (Fin m)).card:ℝ) ≤ 1*ℓ.capacity := by simpa using hb.size
  simpa using hg.lit_sum I zero_le_one hl hc hp (fun i _ => hf i)

end Atlas
end Mott
