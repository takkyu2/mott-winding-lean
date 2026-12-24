module

public import Mott.RewindCut

/-! # One high clock value supplies a retained cut point in a safe region -/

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


def bright (F : Atlas ι p N M H) (I : Current Y F.machine P c) (h : ℝ) (x : Point) :=
  ∃ z, z.2 = F.name x ∧ h ≤ I.outflow z

def lit (ℓ : Layout H) (I : Current Y F.machine P c)
    (G : ℕ → Point → Prop) (h : ℝ) (y : Point) :=
  ∃ i, F.sampleAt ℓ Y P c G i y ∧ h ≤ F.value I i y

theorem Ground.light (hg : F.Ground ℓ (pulse z₀) P c G)
    (hG : ∀ X, G 0 X → ℓ.trace G X)
    (hp : 0 < h) (hx : Safe H (33*ℓ.B) (G 0) x) (hv : F.bright I h x) :
    ∃ y, Near ℓ.B x y ∧ lit ℓ I G h y := by
  obtain ⟨z,hz,he⟩ := hv
  have hs := (hg.fit z.1.1 _ hx.center).sound
  have hr : ℓ.B+3 ≤ H := by have := ℓ.gap; have := ℓ.speed; omega
  obtain ⟨y,hy,ht⟩ := high_before I hg.cuts hg.inspect.cuts hs hr
    ((mem_tiles ℓ.width).mpr rfl) hz
  have hq : Safe H (32*ℓ.B) (G 0) y := hx.shift hy (by omega)
  exact ⟨y,hy,z.1.1,⟨hG _ hq.center,hq,I.occupied (hp.trans_le (he.trans ht)),pulse_free⟩,
    he.trans ht⟩

theorem Ground.lit_sum (hg : F.Ground ℓ (pulse z₀) P c G)
    {V : Finset E} {f : E → Point} {D : ℝ}
    (hd : 0 ≤ D) (hs : ℓ.light D V (parent H ∘ f))
    (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hp : 0 < h) (hv : ∀ u ∈ V, lit ℓ I G h (f u)) :
    V.card*h^2 ≤ ℓ.cost*D*2 := by
  have hh (u) (hu : u ∈ V) :
      1 ≤ (highRows ℓ I G ((parent H ∘ f) u) h).card := by
    obtain ⟨i,ha,ht⟩ := hv u hu
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,f u,rfl,ha,ht⟩⟩
  simpa [pulse] using hg.high I hd hs hn (w := fun _ => h) (fun _ _ => hp.le) hh

end Atlas
end Mott
