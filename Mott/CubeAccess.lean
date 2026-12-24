module

public import Mott.StrataGain
public import Mott.PlotTree

/-! # A confined elementary-hop path in a pair of neighboring subboxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable [NeZero L] {o : Point} {r : ℝ}

def lengthTo (x y : Point) := ∑ i, Nat.dist (x i) (y i)

theorem Adj.wrap_ahead (h : Adj i x y) (L : ℕ) [NeZero L] :
    ahead (wrap L x) i = wrap L y := by
  funext j
  rcases eq_or_ne j i with rfl|hn
  · rw [ahead,Function.update_self,finRotate_apply,wrap,wrap,← h.2]
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_ofNat,Fin.val_one',Nat.mod_add_mod,Nat.add_mod_mod]
  simp [ahead,wrap,hn,h.1 j hn]

theorem edge_access (hL : 3 ≤ L) (h : Adj i x y ∨ Adj i y x) (r : ℝ) :
    wrap L x ≠ wrap L y ∧ r ≤ cubicRates L r (wrap L x) (wrap L y) := by
  have he : ∃ e : Edge L, src e = wrap L x ∧ dst e = wrap L y := by
    rcases h with h|h
    · exact ⟨(wrap L x,i,true),rfl,h.wrap_ahead L⟩
    exact ⟨(wrap L y,i,false),h.wrap_ahead L,rfl⟩
  obtain ⟨e,hs,hd⟩ := he
  rw [← hs,← hd,edge_rate hL r e]
  exact ⟨edge_ne (by omega) _,le_rfl⟩

theorem length_step (h : ∀ j, j ≠ i → z j = x j)
    (hs : Nat.dist (z i) (y i) + 1 = Nat.dist (x i) (y i)) :
    lengthTo z y + 1 = lengthTo x y := by
  have he : ∑ j ∈ univ.erase i, Nat.dist (z j) (y j) =
      ∑ j ∈ univ.erase i, Nat.dist (x j) (y j) :=
    sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
  rw [lengthTo,lengthTo,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _
    (fun j => Nat.dist (x j) (y j)) (mem_univ i),he]
  omega

theorem nearer (hx : x ∈ cube o d) (hy : y ∈ cube o d) (hn : x ≠ y) :
    ∃ z ∈ cube o d, (∃ i, Adj i x z ∨ Adj i z x) ∧ lengthTo z y+1 = lengthTo x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hh (l) (hl : min (x i) (y i) ≤ l ∧ l ≤ max (x i) (y i)) :
      Function.update x i l ∈ cube o d := by
    refine cube_mem.mpr fun j => ?_
    rcases eq_or_ne j i with rfl|hj
    · rw [Function.update_self]; have := cube_mem.mp hx j; have := cube_mem.mp hy j; omega
    rw [Function.update_of_ne hj]; exact cube_mem.mp hx j
  rcases lt_or_gt_of_ne hi with ht|ht
  · refine ⟨_,hh (x i + 1) (by omega),⟨i,.inl ⟨fun j hj => by simp [hj],by simp⟩⟩,
      length_step (i := i) (fun j hj => by simp [hj]) ?_⟩
    rw [Function.update_self]; unfold Nat.dist; omega
  refine ⟨_,hh (x i - 1) (by omega),⟨i,.inr ⟨fun j hj => by simp [hj],by simp; omega⟩⟩,
    length_step (i := i) (fun j hj => by simp [hj]) ?_⟩
  rw [Function.update_self]; unfold Nat.dist; omega

theorem in_cube (hL : 3 ≤ L) (hx : x ∈ cube o d) (hy : y ∈ cube o d)
    (hl : lengthTo x y ≤ k) (r : ℝ) :
    Steps.Access ((cube o d).image (wrap L)) (cubicRates L r) r k (wrap L x) (wrap L y) := by
  induction k generalizing x with
  | zero =>
    by_cases he : x = y
    · subst y; exact .stay (mem_image_of_mem _ hx) _
    obtain ⟨z,_,_,hz⟩ := nearer hx hy he
    omega
  | succ k ih =>
    by_cases he : x = y
    · subst y; exact .stay (mem_image_of_mem _ hx) _
    obtain ⟨z,hz,⟨_,hs⟩,hh⟩ := nearer hx hy he
    obtain ⟨hn,hr⟩ := edge_access hL hs r
    exact .step (mem_image_of_mem _ hx) hn hr (ih hz (by omega))

theorem subbox_length (X : Point) (hu : SideBySide u v) (s t : Site c) :
    lengthTo (child c (child b X u) s) (child c (child b X v) t) ≤ 6*c := by
  have hh (i : Axis) : child b X u i ≤ child b X v i + 1 ∧
      child b X v i ≤ child b X u i + 1 := by
    have := hu i
    unfold Nat.dist at this; unfold child; omega
  refine (sum_le_sum (s := univ) (g := fun _ => 2*c) fun i _ => ?_).trans_eq (by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; ring)
  have h₁ := Nat.mul_le_mul_right c (hh i).1
  have h₂ := Nat.mul_le_mul_right c (hh i).2
  simp only [Nat.add_mul,Nat.one_mul] at h₁ h₂
  unfold Nat.dist child at *
  omega

end BoxGrid
end Mott
