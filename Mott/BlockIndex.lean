module

public import Mott.BoxGrid

/-! # Coordinates of a block and its subblocks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid

abbrev Point := Axis → ℕ

variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}


def parent (b : ℕ) (x : Point) : Point := fun i => x i / b
def child (b : ℕ) (x : Point) (u : Site b) : Point := fun i => x i * b + (u i).val
def digit (hb : 0 < b) (x : Point) : Site b := fun i => ⟨x i % b,Nat.mod_lt _ hb⟩

def Adj (i : Axis) (x y : Point) := (∀ j, j ≠ i → x j = y j) ∧ x i + 1 = y i

def tiles (b : ℕ) (x : Point) : Finset Point := univ.image (child b x)

def cube (o : Point) (b : ℕ) : Finset Point :=
  univ.image fun u : Site b => fun i => o i + (u i).val

theorem child_inj (b : ℕ) (x : Point) : Function.Injective (child b x) := by
  intro a d he; funext i
  exact Fin.ext (Nat.add_left_cancel (congrFun he i))

theorem side_positive (u : Site b) : 0 < b := Nat.zero_lt_of_lt (u 0).isLt

@[simp] theorem parent_child (x : Point) (u : Site b) : parent b (child b x u) = x := by
  funext i
  simp [parent,child,Nat.mul_add_div (side_positive u),Nat.div_eq_of_lt (u i).isLt,
    Nat.mul_comm (x i)]

@[simp] theorem child_parent (hb : 0 < b) (x : Point) :
    child b (parent b x) (digit hb x) = x := by
  funext i
  simp [parent,child,digit,Nat.div_add_mod,Nat.mul_comm]

@[simp] theorem digit_child (hb : 0 < b) (x : Point) (u : Site b) :
    digit hb (child b x u) = u := by
  apply child_inj b x
  simpa only [parent_child] using child_parent hb (child b x u)

@[simp] theorem parent_one (x : Point) : parent 1 x = x := by funext i; simp [parent]

theorem parent_mul (x : Point) (b c : ℕ) :
    parent (b*c) x = parent c (parent b x) := by
  funext i; exact (Nat.div_div_eq_div_mul _ _ _).symm

theorem parent_succ (x : Point) (b k : ℕ) :
    parent (b^(k+1)) x = parent b (parent (b^k) x) := by rw [pow_succ,parent_mul]

theorem mem_tiles (hb : 0 < b) : y ∈ tiles b x ↔ parent b y = x := by
  constructor
  · intro h; obtain ⟨u,_,rfl⟩ := mem_image.mp h; exact parent_child _ _
  rintro rfl; exact mem_image.mpr ⟨_,mem_univ _,child_parent hb y⟩

@[simp] theorem tiles_card (b : ℕ) (x : Point) : (tiles b x).card = b^3 := by
  rw [tiles,card_image_of_injective _ (child_inj b x),card_univ,site_card]

theorem sum_tiles (b : ℕ) (x : Point) (f : Point → ℝ) :
    ∑ y ∈ tiles b x, f y = ∑ u, f (child b x u) :=
  sum_image (child_inj _ _).injOn

theorem cube_mem {o : Point} : x ∈ cube o b ↔ ∀ i, o i ≤ x i ∧ x i < o i + b := by
  constructor
  · intro h; obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact fun i => ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (u i).isLt _⟩
  intro h
  exact mem_image.mpr ⟨fun i => ⟨x i-o i,by have := h i; omega⟩,mem_univ _,
    funext fun i => Nat.add_sub_of_le (h i).1⟩

theorem cube_size (o : Point) (b : ℕ) : (cube o b).card = b^3 := by
  rw [cube,card_image_of_injective,card_univ,site_card]
  intro u v he; funext i
  exact Fin.ext (Nat.add_left_cancel (congrFun he i))

theorem tiles_cube (b : ℕ) (x : Point) : tiles b x = cube (fun i => x i*b) b := rfl

theorem Step.child (h : Step i u v) (x : Point) :
    Adj i (BoxGrid.child b x u) (BoxGrid.child b x v) := by
  exact ⟨fun j hj => by simp [BoxGrid.child,h.1 j hj],
    by simp only [BoxGrid.child,Nat.add_assoc,h.2]⟩

theorem Across.child (h : Across i u v) (ha : Adj i x y) :
    Adj i (BoxGrid.child b x u) (BoxGrid.child b y v) := by
  exact ⟨fun j hj => by simp [BoxGrid.child,h.1 j hj,ha.1 j hj],
    by simp only [BoxGrid.child,Nat.add_assoc,h.2.1,h.2.2,← ha.2,Nat.succ_mul,add_zero]⟩

end BoxGrid
end Mott
