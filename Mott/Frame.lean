module

public import Mott.Mask

/-! # A finite cubic chart retaining all clocks incident to its interior -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}

open Chime
variable {τ : Type} {J R k₀ b a j : ℕ} {θ q : ℝ} {P : PM (Chime L)}

open Calendar
variable {T Q V d : ℕ} {s r w h : ℝ} {X : Finset (Site L)}

set_option synthInstance.maxSize 512
variable [NeZero T] [NeZero L] {p u v : Site T} {i : Axis}


def Interior (p : Site T) (d : ℕ) :=
  ∀ i, d ≤ (p i).val ∧ (p i).val + d < T

omit [NeZero T] in
theorem Interior.mono {d D : ℕ} (hp : Interior p D) (hd : d ≤ D) : Interior p d := by
  intro i; obtain ⟨h₁,h₂⟩ := hp i; omega

omit [NeZero T] in
theorem Interior.shift {d D : ℕ} (hp : Interior p D) (hd : separation p u + d ≤ D) :
    Interior u d := by
  intro i
  obtain ⟨h₁,h₂⟩ := hp i
  have he := ring_le p u i
  unfold ringSep Nat.dist at he
  omega

structure Frame (T L : ℕ) where
  start : Site L
  le : T ≤ L
  lower : 3 ≤ T

namespace Frame
variable (F : Frame T L)

def loc (F : Frame T L) (p : Site T) : Site L :=
  fun i => F.start i + (p i).castLE F.le

omit [NeZero T] [NeZero L] in
theorem injective : Function.Injective F.loc := by
  intro u v h
  funext i
  have he : (u i).castLE F.le = (v i).castLE F.le := add_left_cancel (congrFun h i)
  exact Fin.ext (congrArg (@Fin.val L) he)

omit [NeZero T] in
theorem axis_sep (p u : Site T) (i : Axis) :
    ringSep (F.loc p i) (F.loc u i) =
      min (Nat.dist (p i).val (u i).val) (L - Nat.dist (p i).val (u i).val) := by
  unfold loc
  rw [add_comm (F.start i),add_comm (F.start i),Circle.dist_shift]; rfl

omit [NeZero T] in
theorem expands (p u : Site T) : separation p u ≤ separation (F.loc p) (F.loc u) := by
  refine sum_le_sum fun i _ => ?_
  change ringSep (p i) (u i) ≤ ringSep _ _
  rw [F.axis_sep]
  exact min_le_min_left _ (Nat.sub_le_sub_right F.le _)

omit [NeZero T] in
theorem ahead_loc (hp : (p i).val + 1 < T) :
    F.loc (ahead p i) = ahead (F.loc p) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [loc,ahead,Function.update_self]
    rw [finRotate_apply (F.start i + (p i).castLE F.le),add_assoc]
    congr 1
    apply Fin.ext
    change (finRotate T (p i)).val = _
    have he := rotate_lift (p i)
    have hf := rotate_lift ((p i).castLE F.le)
    rw [finRotate_apply] at hf
    simp only [Fin.val_castLE] at hf
    have := F.le
    split at he <;> split at hf <;> omega
  simp [loc,ahead,h]

theorem behind_loc (hp : 0 < (p i).val) :
    F.loc (behind p i) = behind (F.loc p) i := by
  apply ahead_injective i
  have h : (behind p i i).val + 1 < T := by
    simp only [behind,Function.update_self,finRotate_symm_apply,
      Fin.val_sub_one_of_ne_zero (show p i ≠ 0 from fun h => by simp [h] at hp)]
    omega
  dsimp only
  rw [← F.ahead_loc h,ahead_behind,ahead_behind]

def window (F : Frame T L) : Finset (Site L) :=
  (univ.filter (fun p : Site T => Interior p 1)).image F.loc

omit [NeZero T] [NeZero L] in
theorem mem_window {x : Site L} : x ∈ F.window ↔ ∃ p, Interior p 1 ∧ F.loc p = x := by
  simp [window]

omit [NeZero T] [NeZero L] in
theorem at_window (hp : Interior p 1) : F.loc p ∈ F.window :=
  F.mem_window.mpr ⟨_,hp,rfl⟩

omit [NeZero T] [NeZero L] in
theorem size : F.window.card ≤ T^3 :=
  card_image_le.trans ((card_le_univ _).trans_eq (site_card _))

theorem bond (i : Axis) {x : Site L} (h : x ∈ F.window ∨ ahead x i ∈ F.window) :
    ∃ p : Site T, F.loc p = x ∧ F.loc (ahead p i) = ahead x i := by
  rcases h with h|h
  · obtain ⟨p,hp,rfl⟩ := F.mem_window.mp h
    exact ⟨p,rfl,F.ahead_loc (hp i).2⟩
  obtain ⟨p,hp,he⟩ := F.mem_window.mp h
  refine ⟨behind p i,?_,by rwa [ahead_behind]⟩
  rw [F.behind_loc (hp i).1,he,behind_ahead]

theorem edge (e : ↥(touches F.window)) :
    ∃ q : Edge T, F.loc (src q) = src e.val ∧ F.loc (dst q) = dst e.val := by
  obtain ⟨⟨x,i,_|_⟩,he⟩ := e
  · obtain ⟨p,h₁,h₂⟩ := F.bond i (mem_touches.mp he).symm
    exact ⟨(p,i,false),h₂,h₁⟩
  obtain ⟨p,h₁,h₂⟩ := F.bond i (mem_touches.mp he)
  exact ⟨(p,i,true),h₁,h₂⟩

def lens (F : Frame T L) : ↥(touches F.window) ↪ Edge T where
  toFun e := (F.edge e).choose
  inj' := by
    intro e f h
    have he := (F.edge e).choose_spec
    have hf := (F.edge f).choose_spec
    dsimp only at h
    rw [h] at he
    exact Subtype.ext (edge_unique (F.lower.trans F.le) (he.1.symm.trans hf.1)
      (he.2.symm.trans hf.2))

theorem lens_src (e : ↥(touches F.window)) : F.loc (src (F.lens e)) = src e.val :=
  (F.edge e).choose_spec.1

theorem lens_dst (e : ↥(touches F.window)) : F.loc (dst (F.lens e)) = dst e.val :=
  (F.edge e).choose_spec.2

theorem lens_surj {e : Edge T} (he : Interior (src e) 1 ∨ Interior (dst e) 1) :
    ∃ f, F.lens f = e := by
  have hl : (e.1 e.2.1).val + 1 < T := by
    have hh : Interior e.1 1 ∨ Interior (ahead e.1 e.2.1) 1 := by
      unfold src dst at he; split at he
      · exact he
      exact he.symm
    rcases hh with h|h
    · exact (h _).2
    have hp := (h e.2.1).1
    simp only [ahead,Function.update_self] at hp
    have hh := rotate_lift (e.1 e.2.1)
    split at hh <;> omega
  let f : Edge L := (F.loc e.1,e.2)
  have hf : src f = F.loc (src e) ∧ dst f = F.loc (dst e) := by
    simp only [f,src,dst]
    split <;> simp only [F.ahead_loc hl,and_self]
  have ht : f ∈ touches F.window := by
    rw [mem_touches,hf.1,hf.2]
    exact he.imp (fun h => F.at_window h) (fun h => F.at_window h)
  exact ⟨⟨f,ht⟩,edge_unique F.lower
    (F.injective ((F.lens_src _).trans hf.1)) (F.injective ((F.lens_dst _).trans hf.2))⟩

end Frame
end Mott
