module

public import Winding.PassageRates

/-! # A short path sees a single cluster at its highest remaining scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
variable {d n : ℕ} {G : Point → Prop}

theorem parent_near (hh : 0 < H) (h : Near (H*r) x y) :
    Near r (parent H x) (parent H y) := by
  have h₁ {x y : Point} (h : Near (H*r) x y) (i : Axis) :
      parent H x i ≤ parent H y i + r := by
    have hx := parent_cell hh x i
    have hy := parent_cell hh y i
    have hn := h i
    by_contra! he
    have ht := Nat.mul_le_mul_right H he
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_comm r] at ht
    omega
  exact fun i => ⟨h₁ h i,h₁ h.symm i⟩

theorem child_near (hh : 0 < H) (h : Near r (parent H x) (parent H y)) :
    Near (H*(r+1)) x y := by
  intro i
  have hx := parent_cell hh x i
  have hy := parent_cell hh y i
  have h₁ := Nat.mul_le_mul_right H (h i).1
  have h₂ := Nat.mul_le_mul_right H (h i).2
  rw [Nat.add_mul,Nat.mul_comm r] at h₁ h₂
  rw [Nat.mul_succ]
  omega

variable [NeZero L] {s' : Site L}

def exposed (H d : ℕ) (G : Point → Prop) (δ : Site L) (k : ℕ) (s : Site L) :=
  ∃ y, Near H (coords (s-δ)) y ∧ trouble d G k (parent H y)

theorem cluster (hd : 1024 ≤ d) (hh : 0 < H) (hc : cushioned (radius H d (k+1)) δ s)
    (hs : ¬exposed H d G δ (k+1) s)
    (ht : separation s t ≤ radius H d (k+1))
    (ht' : separation s s' ≤ radius H d (k+1))
    (he : exposed H d G δ k t) (he' : exposed H d G δ k s') :
    separation t s' ≤ 24*extent H d k := by
  obtain ⟨y,hy,hy'⟩ := he
  obtain ⟨z,hz,hz'⟩ := he'
  have h₁ := parent_near hh (((separated_local hc ht).trans hy).mono (room hd H k))
  have h₂ := parent_near hh (((separated_local hc ht').trans hz).mono (room hd H k))
  have hp : Near (5*reach d k) (parent H y) (parent H z) := by
    by_contra hn
    exact hs ⟨_,Near.refl _ _,trouble_pair (by omega) h₁ h₂ hy' hz' hn⟩
  have hn := close_around ((hy.trans (child_near hh hp)).trans hz.symm)
  refine hn.length.trans ?_
  have hw := extent_base (by omega : 2 ≤ d) H k
  unfold extent at *
  rw [Nat.mul_succ,Nat.mul_left_comm H 5]
  omega

structure trimmed (H d : ℕ) (G : Point → Prop) (δ : Site L) (k : ℕ)
    (f : ℕ → Site L) (q : Site L → ℕ) (a b : ℕ) : Prop where
  margin : ∀ j, a ≤ j → j < b → cushioned (extent H d k) δ (f j)
  absent : ∀ j, a ≤ j → j < b → ¬exposed H d G δ k (f j)
  listed : ∀ j, a ≤ j → j < b → q (f j) = 0 → ∃ r < k, exposed H d G δ r (f j)

omit [NeZero L] in
theorem trimmed.part (h : trimmed H d G δ k f q a b) (hu : a ≤ u) (hv : v ≤ b) :
    trimmed H d G δ k f q u v :=
  ⟨fun j h₁ h₂ => h.margin j (hu.trans h₁) (h₂.trans_le hv),
    fun j h₁ h₂ => h.absent j (hu.trans h₁) (h₂.trans_le hv),
    fun j h₁ h₂ => h.listed j (hu.trans h₁) (h₂.trans_le hv)⟩

omit [NeZero L] in
theorem trimmed.down (hd : 1024 ≤ d) (h : trimmed H d G δ (k+1) f q a b)
    (he : ∀ j, a ≤ j → j < b → ¬exposed H d G δ k (f j)) :
    trimmed H d G δ k f q a b := by
  refine ⟨fun j hj hu => (h.margin j hj hu).mono
    (extent_mono (by omega : 2 ≤ d) H (Nat.le_succ k)),he,?_⟩
  intro j hj hu hq
  obtain ⟨r,hr,ht⟩ := h.listed j hj hu hq
  exact ⟨r,lt_of_le_of_ne (by omega) (by rintro rfl; exact he j hj hu ht),ht⟩

end Passage
end Mott.Wind
