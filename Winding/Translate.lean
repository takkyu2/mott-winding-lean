module

public import Winding.Neighbors

/-! # Charts in translated coordinates of the physical torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s t δ : Site L} {ℓ : Layout H} {A : Point → Prop}


def offset (L : ℕ) [NeZero L] (i : Axis) (a : ℕ) : Site L :=
  wrap L (fun j => if j = i then a else 0)

@[simp] theorem offset_zero (i : Axis) : offset L i 0 = 0 := by
  funext j; simp [offset,wrap]

theorem wrap_plus (x y : Point) :
    wrap L (fun j => x j + y j) = wrap L x + wrap L y := by
  funext j
  apply Fin.ext
  simp only [wrap,Pi.add_apply,Fin.val_ofNat,Fin.val_add]
  exact Nat.add_mod _ _ _

theorem wrap_shift (x : Point) (i : Axis) (a : ℕ) :
    wrap L (shift i a x) = wrap L x + offset L i a :=
  wrap_plus x (fun j => if j = i then a else 0)

theorem offset_add (i : Axis) (a b : ℕ) :
    offset L i (a+b) = offset L i a + offset L i b := by
  unfold offset
  rw [← wrap_plus]
  congr 1
  funext j
  split <;> simp

theorem offset_step (i : Axis) (a b : ℕ) (x : Point) :
    wrap L x + offset L i ((a+1)*b) = wrap L (shift i b x) + offset L i (a*b) := by
  rw [Nat.succ_mul,offset_add,wrap_shift,add_assoc,add_comm (offset L i b)]

theorem translation (s t δ : Site L) : separation (s+δ) (t+δ) = separation s t := by
  change ∑ j, ringSep (s j + δ j) (t j + δ j) = _
  exact sum_congr rfl fun j _ => Circle.dist_shift _ _ _

def sceneAt (g : Garden H L) (δ : Site L) (X : Point) : Mott.Frame (3*H) L :=
  ⟨(g.scene X).start+δ,(g.scene X).le,(g.scene X).lower⟩

theorem move_loc (g : Garden H L) (δ : Site L) (X : Point) (p : Site (3*H)) :
    (sceneAt g δ X).loc p = (g.scene X).loc p+δ := by
  funext j
  simp only [Mott.Frame.loc,sceneAt,Pi.add_apply]
  exact add_right_comm _ _ _

theorem local_loc (g : Garden H L) (δ : Site L) (X : Point) (p : Site (3*H)) :
    (sceneAt g δ X).loc p = wrap L (venue H X p)+δ := by rw [move_loc,g.scene_loc]

theorem local_flat (h : Zone H L X) (p : Site (3*H)) :
    coords ((sceneAt g δ X).loc p - δ) = venue H X p := by
  rw [move_loc,add_sub_cancel_right,g.flat h]



theorem local_window (h : Zone H L (parent H x)) :
    wrap L x + δ ∈ (sceneAt g δ (parent H x)).window := by
  obtain ⟨v,hv,he⟩ := (g.scene _).mem_window.mp (g.middle h)
  exact (sceneAt _ _ _).mem_window.mpr ⟨v,hv,by rw [move_loc,he]⟩

theorem local_far (hX : Zone H L X) (hZ : Zone H L Z) (hn : ¬Near 7 X Z) :
    far H (sceneAt g δ X).window (sceneAt g δ Z).window := by
  intro s hs t ht
  obtain ⟨u,hu,rfl⟩ := (sceneAt _ _ _).mem_window.mp hs
  obtain ⟨v,hv,rfl⟩ := (sceneAt _ _ _).mem_window.mp ht
  rw [move_loc,move_loc,translation]
  exact g.scene_far hX hZ hn _ ((g.scene X).mem_window.mpr ⟨_,hu,rfl⟩) _
    ((g.scene Z).mem_window.mpr ⟨_,hv,rfl⟩)

end Mott.Wind
