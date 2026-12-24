module

public import Mott.Repaired

/-! # Putting the physical lattice under the box hierarchy -/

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

variable {r : Point → Prop} {w e : Point → ℝ} {C : ℝ}

variable {G : ℕ → Point → Prop} {s K : ℝ} {h : ℕ}
  {U : Finset E} {f : E → Point}


def refined (b h : ℕ) (G : ℕ → Point → Prop) (k : ℕ) (x : Point) :=
  G (k-h) (parent (b^(h-k)) x)

@[simp] theorem refined_zero :
    refined b h G 0 x ↔ G 0 (parent (b^h) x) := by simp [refined]

theorem refined_up (hk : h ≤ k) :
    refined b h G k x ↔ G (k-h) x := by simp [refined,Nat.sub_eq_zero_of_le hk]

theorem Layered.refine (ha : Layered b d G) (h : ℕ) :
    Layered b (h+d) (refined b h G) := by
  intro k hk x hx
  by_cases hh : h ≤ k
  · have he : k+1-h = k-h+1 := by omega
    rw [refined_up (by omega),he] at hx
    simpa only [standing,refined_up hh] using
      (ha (k-h) (by omega) x hx :
        (standing b G (k-h) x)ᶜ.card ≤ 2)
  have he : standing b (refined b h G) k x = univ := by
    have hq : h-k = 1+(h-(k+1)) := by omega
    ext u
    rw [mem_standing,refined,hq,pow_add,pow_one,parent_mul,parent_child]
    rw [refined] at hx
    rw [show k-h = k+1-h by omega]
    simp [hx]
  rw [he]; simp

theorem Inside.refine (hb : 0 < b) (hx : Inside b d o G (parent (b^h) x)) :
    Inside b (h+d) o (refined b h G) x := by
  constructor
  · rw [pow_add,mem_tiles (by positivity),parent_mul]
    exact (mem_tiles (by positivity)).mp hx.1
  intro k hk
  rw [refined,← parent_mul,← pow_add]
  have ha : k+(h-k) = h+(k-h) := by omega
  rw [ha,pow_add,parent_mul]
  exact hx.2 _ (by omega)

theorem Sparse.refine (hs : Sparse b d s K U (parent (b^h) ∘ f))
    (hu : 2 ≤ s) : Sparse b (h+d) s K U f := by
  intro k hk x
  let j := k-h
  let y := parent (b^(h-k)) x
  have ht := hs j (by unfold j; omega) y
  have hi : U.filter (fun i => parent (b^k) (f i) = x) ⊆
      U.filter (fun i => parent (b^j) (parent (b^h) (f i)) = y) := by
    intro i hh
    obtain ⟨hi,he⟩ := mem_filter.mp hh
    refine mem_filter.mpr ⟨hi,?_⟩
    unfold y j
    rw [← he,← parent_mul,← parent_mul,← pow_add,← pow_add,
      show h+(k-h) = k+(h-k) by omega]
  have he : k = j+(k-j) := by unfold j; omega
  have h₁ : (4:ℝ)^(k-j) ≤ (s^(k-j))^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  rw [show (4:ℝ)^k = 4^j * 4^(k-j) by rw [← pow_add,← he],
    show s^k = s^j * s^(k-j) by rw [← pow_add,← he],mul_pow,← mul_assoc,
    mul_right_comm]
  apply mul_le_mul _ h₁ (by positivity) (le_trans (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)) ht)
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hi))
    (by positivity : 0 ≤ (4:ℝ)^j)) ht

theorem Sparse.image {V : Type} [DecidableEq V] {g : E → V} {q : V → Point}
    (hs : Sparse b d s K U f) (he : ∀ i ∈ U, q (g i) = f i) :
    Sparse b d s K (U.image g) q := by
  intro k hk x
  have h : (U.image g).filter (fun i => parent (b^k) (q i) = x) ⊆
      (U.filter fun i => parent (b^k) (f i) = x).image g := by
    intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,by rwa [he v hv] at hh⟩,rfl⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((card_le_card h).trans card_image_le)) (by positivity)) (hs k hk x)

theorem Sparse.congr (hs : Sparse b d s K U f) {q : E → Point}
    (he : ∀ i ∈ U, q i = f i) : Sparse b d s K U q := by
  classical
  simpa using hs.image (g := id) (q := q) he

def corner (H : ℕ) (x : Point) : Point := fun i => x i * H

@[simp] theorem parent_corner (hh : 0 < H) (x : Point) :
    parent H (corner H x) = x := by
  funext i; simp [parent,corner,hh]

theorem corner_inj (hh : 0 < H) : Function.Injective (corner H) :=
  Function.LeftInverse.injective (parent_corner hh)

end BoxGrid
end Mott
