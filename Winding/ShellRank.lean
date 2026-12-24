module

public import Winding.ShellPack

/-! # The largest compact witness near a point -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}

def radius (b a k : ℕ) := b^(a*k)
def window (b a k : ℕ) := b^(15*a*k)
def marked (b a d : ℕ) (D : Finset Point) (A : Point → Prop) (j : ℕ) :=
  nearTree b d (radius b a j) D A j

def beyond (b a d : ℕ) (D : Finset Point) (A : Point → Prop) (n k : ℕ) (x : Point) :=
  ∀ j, k < j → j ≤ n → ¬marked b a d D A j x

def lastMark (b a d : ℕ) (D : Finset Point) (A : Point → Prop) (n k : ℕ) (x : Point) :=
  marked b a d D A k x ∧ beyond b a d D A n k x

theorem beyond_or_last (b a d : ℕ) (D : Finset Point) (A : Point → Prop) (n k : ℕ) (x : Point) :
    beyond b a d D A n k x ∨ ∃ j ∈ Ioc k n, lastMark b a d D A n j x := by
  classical
  let S := (Ioc k n).filter (fun j => marked b a d D A j x)
  by_cases h : S.Nonempty
  · right
    obtain ⟨hj,h₁⟩ := mem_filter.mp (S.max'_mem h)
    refine ⟨_,hj,h₁,fun j h' hl h₂ => ?_⟩
    exact h'.not_ge (le_max' S _ (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1.trans h',hl⟩,h₂⟩))
  exact Or.inl fun j h₁ h₂ h₃ => h ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,h₃⟩⟩

theorem boost (hb : 4 ≤ b) {i j : ℕ} (h : i < j) : 4*b^i ≤ b^j := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < b) h)
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hb

theorem inside_window (hb : 0 < b) (a k : ℕ) : radius b a k ≤ window b a k :=
  Nat.pow_le_pow_right hb (Nat.mul_le_mul_right _ (by omega))

theorem window_reach (hb : 4 ≤ b) (ha : a ≤ 500) (hk : 8192 ≤ k) :
    window b a k + radius b a k + (window b a k + radius b a k) ≤ reach b (k+1) := by
  have hh := inside_window (show 0 < b by omega) a k
  refine le_trans (b := 4 * window b a k) (by omega) (boost hb ?_)
  have hn := Nat.mul_le_mul_right k (show 15*a < k+1 by omega)
  nlinarith only [hn,hk]

theorem window_room (hb : 4 ≤ b) (ha : 16 ≤ a) (hk : 0 < k) :
    window b a k + (window b a k + radius b a k) ≤ radius b a (16*k) := by
  have hh := inside_window (show 0 < b by omega) a k
  refine le_trans (b := 4 * window b a k) (by omega) (boost hb ?_)
  rw [← mul_assoc a, mul_comm a]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hk

theorem pack_cost (hb : 65536 ≤ b) (ha : 16 ≤ a) (hk : 0 < k) (hm : m ≤ 16*k) :
    2^m * (2*(radius b a k + b^m)+1)^3 ≤ b^((3*a+4)*k) := by
  have hp : 0 < b := by omega
  have he : 2^m ≤ b^k := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num; omega) _
  have hn : b^m ≤ radius b a k :=
    Nat.pow_le_pow_right hp (hm.trans (Nat.mul_le_mul_right k ha))
  have hr : 2*(radius b a k + b^m)+1 ≤ b^((a+1)*k) := by
    have hr₀ : 0 < radius b a k := pow_pos hp _
    have hi : 5*b^(a*k) ≤ b^((a+1)*k) := by
      rw [Nat.add_mul,one_mul,pow_add,mul_comm]
      exact Nat.mul_le_mul_left _ ((show 5 ≤ b by omega).trans (Nat.le_self_pow hk.ne' _))
    exact le_trans (b := 5 * radius b a k) (by omega) hi
  refine (Nat.mul_le_mul he (Nat.pow_le_pow_left hr 3)).trans_eq ?_
  rw [← pow_mul,← pow_add]; congr 1; ring

theorem local_count (hb : 65536 ≤ b) (ha : 16 ≤ a) (ha' : a ≤ 500)
    (hk : 8192 ≤ k) (hn : k ≤ n) (ht : ∀ V, ¬witness b d D A n V)
    (hi : I ⊆ ball (window b a k) p) (hl : ∀ x ∈ I, lastMark b a d D A n k x) :
    I.card ≤ b^((3*a+4)*k) := by
  rcases eq_empty_or_nonempty I with rfl|⟨x,hx⟩
  · simp
  let m := min n (16*k)
  have hm : k ≤ m := by unfold m; omega
  have hm' : m ≤ 16*k := min_le_right _ _
  have hp : 4 ≤ b := by omega
  refine le_trans (packed (by omega) hm (window_reach hp ha' hk) hi (fun x h => (hl x h).1) ?_)
    (pack_cost hb ha (by omega) hm')
  intro h
  rcases min_choice n (16*k) with h₁|h₁
  · change m = n at h₁
    rw [h₁] at h
    exact ht _ h
  change m = 16*k at h₁
  refine (hl x hx).2 m (by omega) (min_le_left _ _) (h.move (mem_ball.mp (hi hx)).symm ?_)
  rw [h₁]
  exact window_room hp ha (by omega)

end Mott.Wind.Shell
