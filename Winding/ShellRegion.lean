module

public import Winding.ShellTower

/-! # A localized trace bound on selections from clean physical boundaries -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}
variable {F : ℕ → Point → Prop} {f e : Point → ℝ} {σ v w C : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point}

theorem shorter_land (hf : Landscape b n σ F f e) (hd : d ≤ n) :
    Landscape b d σ F f e :=
  ⟨hf.regime,fun j hj => hf.layers j (hj.trans_le hd),hf.positive,hf.near⟩

theorem lower_tile (hb : 0 < b) (hx : Inside b n p F x) (hd : d ≤ n) :
    Inside b d (parent (b^d) x) F x :=
  ⟨(mem_tiles (pow_pos hb _)).mpr rfl,fun j hj => hx.2 j (hj.trans hd)⟩

def summit (ℓ : Layout H) (A E : Point → Prop) (l : ℕ) :=
  refined ℓ.b l (ℓ.jointTree A E)

def meanOn (ℓ : Layout H) (A E : Point → Prop) (l : ℕ) (f : Point → ℝ) (p : Point) (k : ℕ) :=
  levels ℓ.b (summit ℓ A E l) f (l+460*k) (tower ℓ p k)

def localExpense (ℓ : Layout H) (l : ℕ) (e : Point → ℝ) (p : Point) (k : ℕ) (C : ℝ) :=
  ∀ y, Near 1 (tower ℓ p k) y → expense ℓ.b e (l+460*k) y ≤ C

def marker (ℓ : Layout H) (A E : Point → Prop) (p : Point) (k l i : ℕ) (x : Point) :=
  sample ℓ A E p k i (parent (ℓ.b^l) x) ∧ ℓ.jointTree A E 0 (parent (ℓ.b^l) x)

namespace RoomAt
variable (h : RoomAt ℓ A E p k)
include h

theorem trace (hc : Climb ℓ g u z L)
    (hf : Landscape ℓ.b (l+ℓ.d) ℓ.σ (summit ℓ A E l) f e)
    (he : localExpense ℓ l e p k C) {a₀ : ℕ → Point}
    (ha : ∀ i ∈ ringsAt ℓ.b k, marker ℓ A E p k l i (a₀ i)) :
    ∑ i ∈ ringsAt ℓ.b k, (f (a₀ i)-meanOn ℓ A E l f p k)^2 ≤ traceCost ℓ.b ℓ.σ * C := by
  have hp := ℓ.base_pos
  have hd := Nat.add_le_add_left (h.top_depth hc) l
  have hs := h.sparse hc (f := parent (ℓ.b^l) ∘ a₀) (fun i hi => (ha i hi).1) (460*k)
  refine local_trace (shorter_land hf hd) ?_ (hs.refine ℓ.growth) (samples_size hc l) ?_
  · intro y hy
    refine ⟨?_,he _ hy⟩
    rw [summit,refined_up (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact h.tower_good hc hy
  intro i hi
  obtain ⟨h₁,h₂⟩ := ha i hi
  obtain ⟨ha',he'⟩ := useful_iff.mp h₂
  refine ⟨?_,lower_tile hp (Inside.refine hp (joint_trace ha' he')) hd⟩
  rw [pow_add,parent_mul]
  exact close_box (pow_pos hp (460*k)) (h.sample_near hi h₁) le_rfl

end RoomAt

end Mott.Wind.Shell
