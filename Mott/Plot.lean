module

public import Mott.Venue

/-! # A padded nonperiodic patch of the physical torus -/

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

open Chime
variable {X Z : Point} {p q : Site (3*H)} [NeZero L] {s t : Site L}


def coords (s : Site L) : Point := fun i => (s i).val

def wrap (L : ℕ) [NeZero L] (x : Point) : Site L := fun i => Fin.ofNat L (x i)

def inner (L : ℕ) (x : Point) := ∀ i, 1 ≤ x i ∧ x i+1 < L

omit [NeZero L] in
theorem coords_inj (L : ℕ) : Function.Injective (@coords L) := by
  intro s t h; exact funext fun i => Fin.ext (congrFun h i)

@[simp] theorem wrap_coords (s : Site L) : wrap L (coords s) = s := by
  funext i; apply Fin.ext; simp [wrap,coords]

theorem coords_wrap (hx : ∀ i, x i < L) : coords (wrap L x) = x := by
  funext i; simp [wrap,coords,Nat.mod_eq_of_lt (hx i)]

omit [NeZero L] in
theorem coords_near (hs : inner L (coords s)) (ht : t ∈ (cubicGraph L).hood s) :
    Near 1 (coords s) (coords t) := by
  have hh := (cubic_sep s ht).2
  rw [sep_self,zero_add] at hh
  intro i
  have hx := hs i
  have he := (ring_le s t i).trans hh
  unfold ringSep Nat.dist at he; unfold coords at *
  omega

structure Garden (H L : ℕ) : Prop where
  side : 0 < H
  fits : 3*H ≤ L

def Zone (H L : ℕ) (X : Point) :=
  ∀ i, 2*H ≤ X i*H ∧ X i*H+3*H ≤ L

omit [NeZero L] in
theorem Zone.pad (h : Zone H L X) : Padded H X := by
  intro i; have := h i; omega

omit [NeZero L] in
theorem Zone.bounds (h : Zone H L X) (p : Site (3*H)) (i : Axis) :
    H ≤ venue H X p i ∧ venue H X p i + H < L := by
  have := h i; have := (p i).isLt
  unfold venue base; omega

omit [NeZero L] in
theorem Zone.inner (h : Zone H L (parent H x)) (hh : 0 < H) : inner L x := by
  intro i
  have := h i
  have := parent_cell hh x i
  omega

namespace Garden
variable (g : Garden H L)

def scene (g : Garden H L) (X : Point) : Frame (3*H) L :=
  ⟨wrap L (base H X),g.fits,by have := g.side; omega⟩

theorem scene_loc (X : Point) (p : Site (3*H)) :
    (g.scene X).loc p = wrap L (venue H X p) := by
  funext i
  apply Fin.ext
  simp only [Frame.loc,scene,wrap,Fin.val_add,Fin.val_ofNat,Fin.val_castLE,venue]
  rw [Nat.mod_add_mod]

theorem flat (h : Zone H L X) (p : Site (3*H)) :
    coords ((g.scene X).loc p) = venue H X p := by
  rw [g.scene_loc]
  exact coords_wrap (fun i => (Nat.le_add_right _ H).trans_lt (h.bounds p i).2)

theorem middle (h : Zone H L (parent H x)) :
    wrap L x ∈ (g.scene (parent H x)).window := by
  obtain ⟨u,hu,he⟩ := venue_at ((mem_tiles g.side).mpr rfl) h.pad
  exact (g.scene _).mem_window.mpr ⟨u,hu.mono g.side,by rw [g.scene_loc,he]⟩

theorem scene_far (hX : Zone H L X) (hZ : Zone H L Z) (hn : ¬Near 7 X Z) :
    far H (g.scene X).window (g.scene Z).window := by
  intro s hs t ht
  by_contra! he
  obtain ⟨p,hp,rfl⟩ := (g.scene X).mem_window.mp hs
  obtain ⟨q,hq,rfl⟩ := (g.scene Z).mem_window.mp ht
  apply hn
  intro i
  have hr := (ring_le _ _ i).trans_lt he
  have h₁ := congrFun (g.flat hX p) i
  have h₂ := congrFun (g.flat hZ q) i
  have h₃ := hX.bounds p i
  have h₄ := hZ.bounds q i
  have h₅ := hX i
  have h₆ := hZ i
  have h₇ := (p i).isLt
  have h₈ := (q i).isLt
  unfold ringSep Nat.dist at hr
  unfold coords venue base at h₁ h₂
  unfold venue base at h₃ h₄
  constructor <;> apply Nat.le_of_mul_le_mul_right _ g.side <;> rw [Nat.add_mul] <;> omega

end Garden
end BoxGrid
end Mott
