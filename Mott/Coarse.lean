module

public import Mott.Mosaic
public import Mott.LocalBalance

/-! # Two threshold estimates and the adjacent-box comparison on the physical law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Parcel S}
variable [Nonempty ι] {V : Type} [Fintype V] [Nonempty V] {M : ℕ}
variable {Z : ℝ} {P : MeshLaw p J B h t} {R : Bench ι V S}
variable {G : ℕ} {η ξ α : ℝ} {Y : Site G → ι → Weighted S}
  {Q : Weighted (Tip S p × ι)} {u v : Site G}

def SideBySide (u v : Site G) := ∀ i, Nat.dist (u i).val (v i).val ≤ 1

theorem beside_self (u : Site G) : SideBySide u u := fun i => by simp

theorem SideBySide.symm (h : SideBySide u v) : SideBySide v u :=
  fun i => by rw [Nat.dist_comm]; exact h i

theorem BoxGrid.Step.beside {i : Axis} (h : BoxGrid.Step i u v) : SideBySide u v := by
  intro j
  rcases eq_or_ne j i with rfl|hn
  · have := h.2; unfold Nat.dist; omega
  simp [h.1 _ hn]

def LinkedBoxes (V : Type) [Fintype V] (B : Matrix S S ℝ) (r : ℝ) (a M : ℕ)
    (Y : Site G → ι → Weighted S) :=
  (∀ u i, (Y u i).total = 1) ∧ ∀ u v, SideBySide u v →
    ∃ R : Bench ι V S, R.Good B r a M ∧ R.lhs = Y u ∧ R.rhs = Y v

structure Checks (Q : Weighted (Tip S p × ι)) (k m : ℕ) (Z ξ : ℝ)
    (Y : Site G → ι → Weighted S) : Prop where
  poor : ∀ u, Q.eval (fun z => z.1.poor k Z (Y u z.2)) ≤ ξ
  upper : ∀ u, Q.eval (fun z => z.1.margin k (Y u z.2)) ≤ ξ
  lower : ∀ u, Q.eval (fun z => z.1.margin m (Y u z.2)) ≤ ξ
  arcs : ∀ u v, SideBySide u v →
    Q.eval (fun z => z.1.early k (Y u z.2) (Y v z.2)) ≤ ξ

structure Comparison (n p J a M k m : ℕ) (t r Z ξ δ η : ℝ) where
  mono : m ≤ k
  scale : 1 ≤ Z
  positive : 0 ≤ ξ
  fits : 2*δ + 8*Z^2*ξ ≤ η
  upper : Room n p J a M k 0 t r 1 δ
  lower : Room n p J a M m 0 t r 1 δ
  scaled : Room n p J a M k (2*m) t r (Z^2) δ

omit [DecidableEq S] in
theorem Tip.early_mono (q : Tip S p) (h : m ≤ k) (A C : Weighted S) :
    q.early m A C ≤ q.early k A C := by
  refine A.eval_mono fun x _ => C.eval_mono fun y _ => flag_mono ?_
  exact fun e => ⟨e.1,e.2.1,e.2.2.mono h⟩

omit [Fintype ι] [Nonempty ι] [DecidableEq S] in
theorem Checks.budget (h : Checks Q k m Z ξ Y) (hm : m ≤ k)
    {l : ℕ} (hl : l = k ∨ l = m) (hu : SideBySide u v) :
    Q.eval (fun z => z.1.budget l (Y u z.2) (Y v z.2)) ≤ 4*ξ := by
  have hx (x : Site G) : Q.eval (fun z => z.1.margin l (Y x z.2)) ≤ ξ := by
    rcases hl with rfl|rfl
    · exact h.upper x
    exact h.lower x
  have hy (x y : Site G) (he : SideBySide x y) :
      Q.eval (fun z => z.1.early l (Y x z.2) (Y y z.2)) ≤ ξ :=
    (Q.eval_mono fun z _ => z.1.early_mono (show l ≤ k by omega) (Y x z.2)
      (Y y z.2)).trans (h.arcs _ _ he)
  simp only [Tip.budget,Q.eval_add]
  linarith only [hx u,hx v,hy u v hu,hy v u hu.symm]

theorem linked_neighbors (P : MeshLaw p J B h t)
    (hx : LinkedBoxes V B r a M Y) (hy : Checks (P.draw ι) k m Z ξ Y)
    (hs : Comparison (Fintype.card ι) p J a M k m t r Z ξ δ η) :
    Neighbors (P.draw ι) k m Z η Y := by
  have hz := hs.scale
  have hn := hs.positive
  have hh : 2*δ+8*ξ ≤ η := by
    have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hz (n := 2)) hn
    linarith only [h₂,hs.fits]
  have he (x y : Site G) (hu : SideBySide x y) : gapOK (P.draw ι) k m Z η (Y x) (Y y) := by
    obtain ⟨R,hg,hl,hr⟩ := hx.2 _ _ hu
    have hg' := hg.scaled P hs.scaled (zero_lt_one.trans_le hz)
    rw [hl,hr] at hg'
    refine hg'.trans ?_
    linarith only [hs.fits,mul_le_mul_of_nonneg_left (hy.budget hs.mono (.inl rfl) hu)
      (sq_nonneg Z)]
  refine ⟨fun u => ?_,fun _ _ _ e => he _ _ e.beside⟩
  obtain ⟨R,hg,hl,hr⟩ := hx.2 _ _ (beside_self u)
  refine ⟨hx.1 u,(hy.poor u).trans (by linarith only [hh,hn,hs.upper.pos]),
    (hy.arcs u u (beside_self u)).trans (by linarith only [hh,hn,hs.upper.pos]),
    ?_,?_,he _ _ (beside_self u)⟩
  · have hg' := hg.plain P hs.upper
    rw [hl,hr] at hg'
    exact hg'.trans (by linarith only [hh,hy.budget hs.mono (.inl rfl) (beside_self u)])
  have hg' := hg.plain P hs.lower
  rw [hl,hr] at hg'
  exact hg'.trans (by linarith only [hh,hy.budget hs.mono (.inr rfl) (beside_self u)])

theorem large_mass [NeZero G] (P : MeshLaw p J B h t) {A : ι → Weighted S}
    (hx : LinkedBoxes V B r a M Y) (hy : Checks (P.draw ι) k m Z ξ Y)
    (hs : Comparison (Fintype.card ι) p J a M k m t r Z ξ δ η)
    (hg : 3 ≤ G) (hα : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (ha : Mosaic Y A)
    (hc : η/2 + 16*G*α ≤ 1/16) (hl : scarcity (P.draw ι) k A ≤ 1/32) :
    1/3 ≤ (P.draw ι).eval (fun z => z.1.cross k (A z.2) (A z.2)) := by
  refine le_trans ?_ ((linked_neighbors P hx hy hs).mass hs.mono hs.scale
    (P.draw_total ι) hg hα he ha)
  linarith only [hc,hl]

end Mott
