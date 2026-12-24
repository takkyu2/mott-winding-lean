module

public import Winding.Adjacent
public import Winding.ArcPanel

/-! # Mass in a bounded family of cycles, from comparisons on adjacent boxes -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512
variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α : ℝ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S}

variable {G : ℕ} {Y : Site G → ι → Weighted S}

def accurate (Q : Weighted (Tip S p × ι)) (E : Finset (Fin p))
    (k m : ℕ) (Z η : ℝ) (Y : Site G → ι → Weighted S) :=
  ∀ u v, SideBySide u v → goodCorrection Q E k m Z η (Y u) (Y v)

theorem large_visible [NeZero G]
    (h : Neighbors Q k m Z η Y) (he : accurate Q E k m Z η Y)
    (hp : m ≤ k) (hz : 1 ≤ Z) (hq : Q.total = 1) (hg : 3 ≤ G)
    (hα : 0 ≤ α) (ha : 12*Z^2*η ≤ α^2) (hs : Mosaic Y A) :
    1 - 2*η - 16*G*(3*α) - 6*scarcity Q k A ≤
      Q.eval (fun z => visible E z.1 k (A z.2) (A z.2)) := by
  have step (u v : Site G) :
      1 - 2*η - 16*G*(3*α) - 4*scarcity Q k (Y v) - 2*scarcity Q k (Y u) ≤
        Q.eval (fun z => visible E z.1 k (Y u z.2) (Y v z.2)) := by
    refine visible_recovered (h.settled v) (h.settled u) hp hz hq (he v v (beside_self _)) ?_
    let f := fun x => shineMean Q E k m Z (Y x) (Y v)
    have hh : 0 ≤ 3*α := by positivity
    have hd : BoxGrid.Paved univ f (fun _ => 3*α) := by
      refine ⟨fun _ => hh,?_⟩
      intro x y i _ _ hxy
      exact (shine_adjacent (h.settled x) (h.settled y) (h.step i x y hxy)
        hp hz hq hα ha _ (he x x (beside_self _)) (he y y (beside_self _))
        (he x y hxy.beside)).trans (le_add_of_nonneg_right hh)
    exact hd.diameter hh (fun _ => le_rfl) hg (by simp) (mem_univ _) (mem_univ _)
  let R := unif (Site G)
  have hh := R.eval_mono fun i _ => R.eval_mono fun j _ => step i j
  have total := unif_total (Site G)
  unfold R at hh
  simp only [Weighted.eval_sub,Weighted.const_eval _ total,Weighted.eval_mul,
    hs.scarcity_avg] at hh
  refine le_trans (by linarith only : _ ≤
    1 - 2*η - 16*G*(3*α) - 4*scarcity Q k A - 2*scarcity Q k A) (hh.trans_eq ?_)
  conv_lhs =>
    arg 2
    ext i
    rw [Weighted.eval_swap]
  rw [Weighted.eval_swap]
  exact Q.eval_congr fun z _ => (hs.bilinear _ (blend E z.1 k)).symm

def covered (E : Finset (Fin p)) (A : ι → Weighted S) [Fintype ι] (q : Tip S p) :=
  (unif ι).eval fun i => (A i).eval (touched E q)

theorem coverage [NeZero G] [Fintype ι] {Q : Weighted (Tip S p)}
    (h : Neighbors (Q.paired (unif ι)) k m Z η Y)
    (he : accurate (Q.paired (unif ι)) E k m Z η Y)
    (hp : m ≤ k) (hz : 1 ≤ Z) (hq : (Q.paired (unif ι)).total = 1)
    (hg : 3 ≤ G) (hα : 0 ≤ α) (ha : 12*Z^2*η ≤ α^2) (hs : Mosaic Y A)
    (ht : ∀ i, (A i).total = 1) :
    1 - 2*η - 16*G*(3*α) - 6*scarcity (Q.paired (unif ι)) k A -
      2*Q.eval (arcHits E A) ≤ Q.eval (covered E A) := by
  have hl := large_visible h he hp hz hq hg hα ha hs
  rw [sub_le_iff_le_add]
  refine hl.trans ?_
  rw [Weighted.paired_eval,← Q.eval_mul,← Q.eval_add]
  refine Q.eval_mono fun z _ => ?_
  rw [covered,arcHits,← Weighted.eval_mul,← Weighted.eval_add]
  exact Weighted.eval_mono _ fun i _ => visible_touched _ _ _ (ht _)

end Mott.Wind
