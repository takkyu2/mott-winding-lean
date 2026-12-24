module

public import Mott.Physical

/-! # Coverage of a range of physical locations by surviving nodes -/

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

variable {θ : ℝ}


namespace Layout

def sideAt (ℓ : Layout H) (k : ℕ) := H*ℓ.b^k
def plot (ℓ : Layout H) := tiles (ℓ.sideAt ℓ.d) ℓ.o
def nodes (ℓ : Layout H) (k : ℕ) := tiles (ℓ.b^(ℓ.d-k)) ℓ.o
def held (ℓ : Layout H) (A : Point → Prop) :=
  spine ℓ.b ℓ.d ℓ.o (ready ℓ.b A)
def clear (ℓ : Layout H) (k m : ℕ) (A : Point → Prop) :=
  Safe (ℓ.sideAt k) (radius ℓ k m) (ℓ.held A k)

theorem side_pos (ℓ : Layout H) (k : ℕ) : 0 < ℓ.sideAt k :=
  Nat.mul_pos ℓ.width (pow_pos ℓ.base_pos _)

theorem plot_iff (hk : k ≤ ℓ.d) :
    x ∈ ℓ.plot ↔ parent (ℓ.sideAt k) x ∈ ℓ.nodes k := by
  have hb := ℓ.base_pos
  rw [nodes,plot,mem_tiles (ℓ.side_pos _),mem_tiles (by positivity),← parent_mul,
    sideAt,sideAt,Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hk]

theorem plot_bottom : x ∈ ℓ.plot ↔ parent H x ∈ ℓ.blocks := by
  simpa only [sideAt,nodes,Nat.sub_zero,pow_zero,mul_one,blocks] using
    (plot_iff (x := x) (Nat.zero_le ℓ.d))

theorem zoned.inner (h : ℓ.zoned L) (hx : x ∈ ℓ.plot) : BoxGrid.inner L x :=
  (h _ (plot_bottom.mp hx)).inner ℓ.width

theorem held.occupied (h : ℓ.held A k X) (hk : k ≤ ℓ.d) : ℓ.occupied A := by
  have hg : Layered ℓ.b ℓ.d (ready ℓ.b A) := fun _ _ _ h => (one_hole h).trans (by decide)
  obtain ⟨V,_,hc,_,hu⟩ := (hg.spine ℓ.base_pos ℓ.o).binary ℓ.scale.wide hk h
  obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < V.card by rw [hc]; positivity)
  exact ⟨Y,spine_zero.mp (hu Y hy)⟩

theorem clear.inner (hs : ℓ.clear k m A x) (hk : k ≤ ℓ.d) (hz : ℓ.zoned L)
    (y : Point) (hy : Near (radius ℓ k m) x y) : BoxGrid.inner L y :=
  hz.inner ((plot_iff hk).mpr (hs y hy).1)

def noise (ℓ : Layout H) (k m : ℕ) (θ : ℝ) :=
  let u := upperLoss ℓ.b ℓ.d ℓ.n 1 θ
  u + (((2*radius ℓ k m+1)^3:ℕ):ℝ)*(u+2*1*θ^(2^k))

theorem noise_nonneg (ℓ : Layout H) (k m : ℕ) (h : 0 ≤ θ) : 0 ≤ ℓ.noise k m θ := by
  unfold noise upperLoss; dsimp; positivity

theorem static_noise {Q : Weighted Ω} {test : Ω → Point → Prop}
    (ht : Rare ℓ.b ℓ.n 1 Q test 1 θ) (ht' : θ ≤ 1/2) (hk : k ≤ ℓ.n)
    (hx : ℓ.clear k m A x) :
    Q.event (fun c => blown ℓ.b ℓ.d ℓ.n ℓ.o test c ∨ ¬ℓ.clear k m (test c) x)
      ≤ ℓ.noise k m θ := by
  refine (Q.event_or _ _).trans (add_le_add (ht.top _ _) ?_)
  let W := ball (radius ℓ k m) x
  let e := fun y => dropped ℓ.b ℓ.d ℓ.o test k (parent (ℓ.sideAt k) y)
  refine (Q.event_union W e ?_).trans ?_
  · intro c _ h
    obtain ⟨y,hy⟩ := not_forall.mp h
    obtain ⟨hy,he⟩ := not_imp.mp hy
    exact ⟨y,mem_ball.mpr hy,he⟩
  have he (y) (hy : y ∈ W) := ht.chain ht' ℓ.height hk (hx y (mem_ball.mp hy)).1
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ball_card _ _)) ?_
  have := ht.rate; unfold upperLoss; positivity

end Layout
end Atlas
end Mott
