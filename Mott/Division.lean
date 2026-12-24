module

public import Mott.BlockIndex

/-! # Nested block addresses and sums -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}


theorem tiles_disjoint (hb : 0 < b) (hne : x ≠ y) :
    Disjoint (tiles b x) (tiles b y) :=
  disjoint_left.mpr fun _ hx hy => hne (((mem_tiles hb).mp hx).symm.trans ((mem_tiles hb).mp hy))

theorem tiles_mul (hb : 0 < b) (hc : 0 < c) (x : Point) :
    tiles (b*c) x = (tiles c x).biUnion (tiles b) := by
  ext y
  rw [mem_tiles (by positivity),parent_mul,mem_biUnion]
  constructor
  · exact fun h => ⟨parent b y,(mem_tiles hc).mpr h,(mem_tiles hb).mpr rfl⟩
  rintro ⟨z,hz,hy⟩
  rw [(mem_tiles hb).mp hy]; exact (mem_tiles hc).mp hz

theorem sum_tiles_mul (hb : 0 < b) (hc : 0 < c) (x : Point) (f : Point → ℝ) :
    ∑ y ∈ tiles (b*c) x, f y = ∑ z ∈ tiles c x, ∑ y ∈ tiles b z, f y := by
  rw [tiles_mul hb hc,sum_biUnion (fun _ _ _ _ h => tiles_disjoint hb h)]

@[simp] theorem tiles_one (x : Point) : tiles 1 x = {x} := by
  ext y
  rw [mem_tiles one_pos,parent_one,mem_singleton]

theorem tiles_subset (hb : 0 < b) (hc : 0 < c) (hy : y ∈ tiles c x) :
    tiles b y ⊆ tiles (b*c) x :=
  fun _ h => by rw [tiles_mul hb hc]; exact mem_biUnion.mpr ⟨y,hy,h⟩

theorem tiles_up (hb : 0 < b) (h : k ≤ d) (hx : x ∈ tiles (b^d) z) :
    parent (b^k) x ∈ tiles (b^(d-k)) z := by
  rw [mem_tiles (by positivity),← parent_mul,← pow_add,Nat.add_sub_of_le h]
  exact (mem_tiles (by positivity)).mp hx

theorem child_tiles (x : Point) (u : Site b) : child b x u ∈ tiles b x :=
  mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem member_up (hb : 0 < b) (k : ℕ) (x : Point) : x ∈ tiles (b^k) (parent (b^k) x) :=
  (mem_tiles (by positivity)).mpr rfl

theorem partition_up (hb : 0 < b) (h : k ≤ d) (z : Point) (f : Point → ℝ) :
    ∑ x ∈ tiles (b^d) z, f x =
      ∑ y ∈ tiles (b^(d-k)) z, ∑ x ∈ tiles (b^k) y, f x := by
  rw [← sum_tiles_mul (by positivity) (by positivity),← pow_add,Nat.add_sub_of_le h]

def expense (b : ℕ) (e : Point → ℝ) (k : ℕ) (x : Point) :=
  ∑ y ∈ tiles (b^k) x, e y

theorem expense_nonneg {e : Point → ℝ} (he : ∀ x, 0 ≤ e x) (b k : ℕ) (x : Point) :
    0 ≤ expense b e k x := sum_nonneg fun _ _ => he _

@[simp] theorem expense_zero (b : ℕ) (e : Point → ℝ) (x : Point) : expense b e 0 x = e x := by
  simp [expense]

theorem expense_step (hb : 0 < b) (e : Point → ℝ) (k : ℕ) (x : Point) :
    expense b e (k+1) x = ∑ u, expense b e k (child b x u) := by
  unfold expense
  rw [pow_succ,sum_tiles_mul (by positivity) hb,sum_tiles b]

theorem expense_le {e : Point → ℝ} (hb : 0 < b) (he : ∀ x, 0 ≤ e x)
    (x : Point) (k : ℕ) (u : Site b) :
    expense b e k (child b x u) ≤ expense b e (k+1) x := by
  rw [expense_step hb]
  exact single_le_sum (f := fun v => expense b e k (child b x v))
    (fun _ _ => expense_nonneg he _ _ _) (mem_univ u)

end BoxGrid
end Mott
