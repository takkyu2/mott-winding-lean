module

public import Mott.CubeAccess

/-! # The uniform distribution on a physical box, with two nested coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable [NeZero L] {o : Point} {r : ℝ}

def inside (L b : ℕ) [NeZero L] (x : Point) (v : Site b) := wrap L (child b x v)

def boxLaw (L b : ℕ) [NeZero L] (x : Point) := (unif (Site b)).push (inside L b x)

theorem boxLaw_total (L b : ℕ) [NeZero L] [NeZero b] (x : Point) :
    (boxLaw L b x).total = 1 := ((unif _).push_total _).trans (unif_total _)

theorem boxLaw_eval (L b : ℕ) [NeZero L] (x : Point) (f : Site L → ℝ) :
    (boxLaw L b x).eval f = (∑ z ∈ tiles b x, f (wrap L z)) / (b:ℝ)^3 := by
  rw [boxLaw,Weighted.push_eval,unif_eval,sum_tiles,site_card,Nat.cast_pow]
  rfl

theorem boxLaw_mul (L : ℕ) [NeZero L] (hb : 0 < b) (hc : 0 < c)
    (x : Point) (f : Site L → ℝ) :
    (boxLaw L (b*c) x).eval f =
      (unif (Site c)).eval (fun u => (boxLaw L b (child c x u)).eval f) := by
  simp only [boxLaw_eval,unif_eval,site_card,Nat.cast_pow,Nat.cast_mul,mul_pow,← sum_div,
    div_div]
  rw [sum_tiles_mul hb hc,sum_tiles c]

theorem child_eq {v : Site b} (he : child b x u = child b y v) : x = y ∧ u = v := by
  have hx : x = y := by simpa only [parent_child] using congrArg (parent b) he
  subst y
  exact ⟨rfl,child_inj _ _ he⟩

end BoxGrid


open BoxGrid
namespace Atlas.Layout

variable {H l j : ℕ} {ℓ : Layout H} [NeZero L] {x y : Point}

instance base_nonzero (ℓ : Layout H) : NeZero ℓ.b := ⟨ℓ.base_pos.ne'⟩

instance side_nonzero (ℓ : Layout H) (k : ℕ) : NeZero (ℓ.sideAt k) := ⟨(ℓ.side_pos k).ne'⟩

abbrev Index (ℓ : Layout H) (l : ℕ) := Site (ℓ.b^(ℓ.d-l))
abbrev Offset (ℓ : Layout H) (l k : ℕ) := Site (ℓ.b^(l-k))

def root (ℓ : Layout H) (l : ℕ) (i : ℓ.Index l) := child (ℓ.b^(ℓ.d-l)) ℓ.o i

def sub (ℓ : Layout H) (l k : ℕ) (i : ℓ.Index l) (u : ℓ.Offset l k) :=
  child (ℓ.b^(l-k)) (ℓ.root l i) u

def site (ℓ : Layout H) (L l k : ℕ) [NeZero L] (i : ℓ.Index l) (u : ℓ.Offset l k)
    (w : Site (ℓ.sideAt k)) := inside L (ℓ.sideAt k) (ℓ.sub l k i u) w

def area (ℓ : Layout H) (L l : ℕ) [NeZero L] (i : ℓ.Index l) :=
  boxLaw L (ℓ.sideAt l) (ℓ.root l i)

def small (ℓ : Layout H) (L l k : ℕ) [NeZero L] (u : ℓ.Offset l k) (i : ℓ.Index l) :=
  boxLaw L (ℓ.sideAt k) (ℓ.sub l k i u)

theorem root_mem (ℓ : Layout H) (l : ℕ) (i : ℓ.Index l) : ℓ.root l i ∈ ℓ.nodes l :=
  child_tiles _ _

theorem area_mosaic (L : ℕ) [NeZero L] (hk : k ≤ l) (ℓ : Layout H) :
    Mosaic (ℓ.small L l k) (ℓ.area L l) := by
  intro i f
  have he : ℓ.sideAt l = ℓ.sideAt k * ℓ.b^(l-k) := by
    rw [sideAt,sideAt,Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  rw [area,he,boxLaw_mul L (ℓ.side_pos k) (pow_pos ℓ.base_pos _)]
  rfl

theorem area_plot (L : ℕ) [NeZero L] (hl : l ≤ ℓ.d) (f : Site L → ℝ) :
    (unif (ℓ.Index l)).eval (fun i => (ℓ.area L l i).eval f) =
      (boxLaw L (ℓ.sideAt ℓ.d) ℓ.o).eval f := by
  have he : ℓ.sideAt ℓ.d = ℓ.sideAt l * ℓ.b^(ℓ.d-l) := by
    rw [sideAt,sideAt,Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hl]
  rw [he,boxLaw_mul L (ℓ.side_pos l) (pow_pos ℓ.base_pos _)]
  rfl

theorem sub_mem (hk : k ≤ l) (i : ℓ.Index l) (u : ℓ.Offset l k)
    (w : Site (ℓ.sideAt k)) :
    child (ℓ.sideAt k) (ℓ.sub l k i u) w ∈ tiles (ℓ.sideAt l) (ℓ.root l i) := by
  have he : ℓ.sideAt l = ℓ.sideAt k * ℓ.b^(l-k) := by
    rw [sideAt,sideAt,Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  rw [he]
  exact tiles_subset (ℓ.side_pos k) (pow_pos ℓ.base_pos _) (child_tiles (ℓ.root l i) u)
    (child_tiles _ w)

theorem root_plot (hl : l ≤ ℓ.d) (i : ℓ.Index l) (hx : x ∈ tiles (ℓ.sideAt l) (ℓ.root l i)) :
    x ∈ ℓ.plot := (plot_iff hl).mpr (by
  rw [(mem_tiles (ℓ.side_pos _)).mp hx]; exact root_mem _ _ _)

theorem zoned.unwrap (hz : ℓ.zoned L) (hx : x ∈ ℓ.plot) : coords (wrap L x) = x :=
  coords_wrap fun i => by have := (hz.inner hx) i; omega

theorem zoned.inj (hz : ℓ.zoned L) (hx : x ∈ ℓ.plot) (hy : y ∈ ℓ.plot)
    (he : wrap L x = wrap L y) : x = y := by
  rw [← hz.unwrap hx,he,hz.unwrap hy]

end Atlas.Layout
end Mott
