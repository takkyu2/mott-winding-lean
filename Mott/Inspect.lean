module

public import Mott.Atlas

/-! # Spatial support and multiplicity of the backward inspection -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}


structure Inspects (F : Atlas ι p N M H) (B K : ℕ) (Y : Survey (Port p N M)) : Prop where
  row : Y.row = N
  short : Y.limit < M+1
  range : Y.limit*B+3 ≤ H
  cuts : OnCuts Y.starts
  observed : 0 < Y.limit → ∀ z ∈ Y.starts, F.Listed z ∧ F.Sound B (F.box z)
  load : ∀ X, (Y.starts.filter fun z => F.box z = X).card ≤ K

theorem Sound.reverse (h : F.Sound B (F.box z)) (hz : F.Listed z)
    (hw : W*B+3 ≤ H) (hn : n ≤ W*(N+1)) (c : Toss ι) :
    Near (W*B) (F.loc z) (F.loc (back (F.machine.run c) z n)) := by
  obtain ⟨u,hu,he,he'⟩ := h.center hz rfl (by omega)
  obtain ⟨v,hv,hd⟩ := h.view.locate h.speed (hu.mono hw)
    (back (F.machine.run c) z) he' (fun l => ⟨c,apply_back _ _ _⟩) hn
  rw [← he,hv,loc,h.read v (hu.shift (by omega))]
  exact Interior_near hu hd (by omega)

theorem count_blocks {α : Type} [DecidableEq α] (f : α → Point) {V : Finset α}
    (h : ∀ X, (V.filter (fun z => f z = X)).card ≤ K) (x : Point) :
    (V.filter fun z => Near 1 x (f z)).card ≤ 27*K := by
  let U := V.filter fun z => Near 1 x (f z)
  have he : U ⊆ (ball 1 x).biUnion (fun X => V.filter fun z => f z = X) := by
    intro z hz
    rw [mem_biUnion]
    unfold U at hz; rw [mem_filter] at hz
    exact ⟨f z,mem_ball.mpr hz.2,mem_filter.mpr ⟨hz.1,rfl⟩⟩
  refine (card_le_card he).trans (card_biUnion_le.trans
    ((sum_le_sum (fun X _ => h X)).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right K (ball_card _ _)

namespace Inspects
variable (h : F.Inspects B K Y)
include h

theorem limit (c : Toss ι) (z : Port p N M) :
    Y.length (F.machine.run c) z ≤ Y.limit*(N+1) := by
  rw [Survey.length,h.row]
  exact Nat.mul_le_mul_right _ (Y.bound _ _)

theorem time_bound (c : Toss ι) (z : Port p N M) :
    Y.length (F.machine.run c) z < (M+1)*(N+1) :=
  (h.limit _ _).trans_lt (Nat.mul_lt_mul_of_pos_right h.short (by omega))

theorem locked (hr : Y.limit*B+R ≤ H) (x : Point) (i : Fin (M+1)) (c : Toss ι) :
    ((ball R x).filter fun y => F.loc (F.mark i y) = y ∧
      Y.locked (F.machine.run c) (F.mark i y)).card ≤ 27*K := by
  let V := Y.starts.filter fun z => Near 1 (parent H x) (F.box z)
  let g := F.machine.run c
  let f := fun z => (ball R x).filter fun y => F.loc (F.mark i y) = y ∧
    asks g z (Y.length g z) (F.mark i y)
  have hc (z) : (f z).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy u hu
    obtain ⟨_,he,n,_,hn,h₁⟩ := mem_filter.mp hy
    obtain ⟨_,he',m,_,hm,h₂⟩ := mem_filter.mp hu
    have ha : n = m := F.clock.unique_time (z := z) (c := c) rfl
      (hn.trans_lt (h.time_bound c z)) (hm.trans_lt (h.time_bound c z)) (by rw [h₁,h₂]; rfl)
    subst m
    exact he.symm.trans ((congrArg F.loc (h₁.symm.trans h₂)).trans he')
  refine le_trans (card_le_card (t := V.biUnion f) ?_) (card_biUnion_le.trans ?_)
  · intro y hy
    obtain ⟨hm,he,z,hz,ha⟩ := mem_filter.mp hy
    refine mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,?_⟩,mem_filter.mpr ⟨hm,he,ha⟩⟩
    obtain ⟨n,hn',hn,he'⟩ := ha
    have ht : 0 < Y.limit := by
      by_contra! hu
      have he := hn.trans (h.limit c z)
      rw [Nat.eq_zero_of_le_zero hu,zero_mul] at he
      omega
    obtain ⟨h₁,h₂⟩ := h.observed ht z hz
    have hl := h₂.reverse h₁ h.range (hn.trans (h.limit c z)) c
    rw [he',he] at hl
    exact close_box (by have := h.range; omega) ((mem_ball.mp hm).trans hl.symm) (by omega)
  refine (sum_le_sum (s := V) (fun z _ => hc z)).trans ?_
  rw [sum_const,smul_eq_mul,mul_one]
  exact count_blocks _ h.load _

end Inspects
end Atlas
end Mott
