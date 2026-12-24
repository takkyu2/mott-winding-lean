module

public import Mott.Normalized
public import Mott.Holes

/-! # From local balance to a large-box cycle mass by comparison along columns -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {k m : ℕ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S} {Z η α : ℝ}
variable {V : Type} [Fintype V] [Nonempty V] {G : ℕ} [NeZero G]
  {X : V → ι → Weighted S} {Y : Site G → ι → Weighted S}

def Mosaic (X : V → ι → Weighted S) (A : ι → Weighted S) :=
  ∀ i f, (A i).eval f = (unif V).eval fun u => (X u i).eval f

namespace Mosaic

theorem scarcity_avg (h : Mosaic X A) (Q : Weighted (Tip S p × ι)) (k : ℕ) :
    (unif V).eval (fun i => scarcity Q k (X i)) = scarcity Q k A := by
  unfold scarcity Tip.density
  rw [Weighted.eval_swap]
  refine Q.eval_congr fun z _ => ?_
  rw [Weighted.eval_sub,Weighted.const_eval _ (unif_total _),h]

omit [Fintype S] [Nonempty V] in
theorem bilinear (h : Mosaic X A) (i : ι) (f : S → S → ℝ) :
    (A i).eval (fun x => (A i).eval (f x)) =
      (unif V).eval fun u => (unif V).eval fun v =>
        (X u i).eval fun x => (X v i).eval (f x) := by
  unfold Mosaic at h
  simp_rw [h]
  exact (unif V).eval_congr fun u _ => (X u i).eval_swap (unif V) _

omit [Nonempty V] in
theorem cross_avg (h : Mosaic X A) (Q : Weighted (Tip S p × ι)) (k : ℕ) :
    (unif V).eval (fun i => (unif V).eval fun j =>
      Q.eval fun z => z.1.cross k (X i z.2) (X j z.2)) =
        Q.eval (fun z => z.1.cross k (A z.2) (A z.2)) := by
  conv_lhs =>
    arg 2
    ext i
    rw [(unif V).eval_swap Q]
  rw [(unif V).eval_swap Q]
  exact Q.eval_congr fun z _ => (h.bilinear _ (z.1.coupled k)).symm

theorem combine (h : Mosaic X A) {e : ℝ}
    (hh : ∀ i j, e - 2*scarcity Q k (X i) - scarcity Q k (X j) ≤
      Q.eval (fun z => z.1.cross k (X i z.2) (X j z.2))) :
    e - 3*scarcity Q k A ≤ Q.eval (fun z => z.1.cross k (A z.2) (A z.2)) := by
  rw [← h.cross_avg]
  have hu := (unif V).eval_mono fun i _ => (unif V).eval_mono fun j _ => hh i j
  simp only [Weighted.eval_sub,Weighted.const_eval _ (unif_total V),Weighted.eval_mul,
    h.scarcity_avg] at hu
  linarith only [hu]

end Mosaic

structure Neighbors (Q : Weighted (Tip S p × ι)) (k m : ℕ) (Z η : ℝ)
    (Y : Site G → ι → Weighted S) : Prop where
  settled : ∀ u, Settled Q k m Z η (Y u)
  step : ∀ i u v, BoxGrid.Step i u v → gapOK Q k m Z η (Y u) (Y v)

namespace Neighbors

omit [NeZero G] in
theorem along (h : Neighbors Q k m Z η Y) (hp : m ≤ k) (hz : 1 ≤ Z) (hq : Q.total = 1)
    (hg : 3 ≤ G) (hα : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (u v : Site G) :
    |covMass Q k m Z (Y u) (Y u) - covMass Q k m Z (Y v) (Y u)| ≤ 16*G*α := by
  let f := fun x => covMass Q k m Z (Y x) (Y u)
  have hd : BoxGrid.Paved univ f (fun _ => α) := by
    refine ⟨fun _ => hα,?_⟩
    intro x y i _ _ hxy
    exact ((h.settled x).adjacent (h.settled y) (h.step i x y hxy)
      hp hz hq hα he _).trans (le_add_of_nonneg_right hα)
  exact hd.diameter hα (fun _ => le_rfl) hg (by simp) (mem_univ _) (mem_univ _)

theorem mass (h : Neighbors Q k m Z η Y) (hp : m ≤ k) (hz : 1 ≤ Z) (hq : Q.total = 1)
    (hg : 3 ≤ G) (hα : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (ha : Mosaic Y A) :
    1/2 - η/2 - 16*G*α - 3*scarcity Q k A ≤
      Q.eval (fun z => z.1.cross k (A z.2) (A z.2)) :=
  ha.combine fun i j => (h.settled i).recovered (h.settled j) hp hz hq (h.along hp hz hq hg hα he i j)

end Neighbors
end Mott
