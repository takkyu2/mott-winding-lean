module

public import Winding.Cover

/-! # Transport of a selected coordinate of the cycle vector

The cycle and the multiplier may both depend on the *entire* cut,
provided the choice stays fixed as the observation box moves. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α τ δ : ℝ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S}
  {G : ℕ} {Y : Site G → ι → Weighted S}

theorem coordinate_bound (q : Tip S p) (k m : ℕ) (Z : ℝ)
    (A B : Weighted S) (a : Finset (Fin p)) {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    2*(w*q.vector k m Z A a - w*q.vector k m Z B a)^2 ≤
      q.normGap k m Z A A + q.normGap k m Z B B - 2*q.normGap k m Z A B +
        2*(1-q.fraction k m Z A)^2 + 2*(1-q.fraction k m Z B)^2 := by
  have he : (w*q.vector k m Z A a - w*q.vector k m Z B a)^2 ≤
      q.scaled k m Z A A + q.scaled k m Z B B - 2*q.scaled k m Z A B := by
    let v : Finset (Fin p) → ℝ := fun i => if i = a then w else 0
    have hv : ∑ i, v i * v i ≤ 1 := by
      simpa [v,ite_mul] using (mul_le_of_le_one_left hw.1 hw.2).trans hw.2
    simp only [Tip.gram]
    simpa [v,mul_ite,mul_comm w] using
      gram_difference (q.vector k m Z A) (q.vector k m Z B) v hv
  unfold Tip.normGap
  nlinarith only [he,sq_nonneg (2-q.fraction k m Z A-q.fraction k m Z B)]

def coord (Q : Weighted (Tip S p × ι)) (k m : ℕ) (Z : ℝ)
    (w : Tip S p × ι → ℝ) (a : Fin p) (A : ι → Weighted S) :=
  Q.eval fun z => w z * z.1.vector k m Z (A z.2) (orbit z.1.2 a)

variable {w : Tip S p × ι → ℝ}

theorem coordinate_step (ha : Settled Q k m Z η A) (hb : Settled Q k m Z η B)
    (hg : gapOK Q k m Z η A B) (h : m ≤ k) (hz : 1 ≤ Z) (hq : Q.total = 1)
    (hp : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (hw : ∀ z, w z ∈ Set.Icc (0:ℝ) 1) (a : Fin p) :
    |coord Q k m Z w a A - coord Q k m Z w a B| ≤ α := by
  refine Q.eval_cs hq ?_ hp
  have hu := Q.eval_mono fun z _ => coordinate_bound z.1 k m Z (A z.2) (B z.2)
    (orbit z.1.2 a) (hw z)
  simp only [Q.eval_mul,Q.eval_sub,Q.eval_add] at hu
  have hn := (abs_nonneg _).trans ha.above
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hz (n := 2)) hn
  linarith only [hu,ha.normalized h hz,hb.normalized h hz,hh,he,
    (abs_le.mp ha.scaled).2,(abs_le.mp hb.scaled).2,(abs_le.mp hg).1]

theorem coordinate_path (h : Neighbors Q k m Z η Y) (hp : m ≤ k)
    (hz : 1 ≤ Z) (hq : Q.total = 1) (hg : 3 ≤ G)
    (hα : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (hw : ∀ z, w z ∈ Set.Icc (0:ℝ) 1)
    (a : Fin p) (u v : Site G) :
    |coord Q k m Z w a (Y u) - coord Q k m Z w a (Y v)| ≤ 16*G*α := by
  let f := fun x => coord Q k m Z w a (Y x)
  have hd : BoxGrid.Paved univ f (fun _ => α) := by
    refine ⟨fun _ => hα,?_⟩
    intro x y i _ _ hxy
    exact (coordinate_step (h.settled x) (h.settled y) (h.step i x y hxy)
      hp hz hq hα he hw a).trans (le_add_of_nonneg_right hα)
  exact hd.diameter hα (fun _ => le_rfl) hg (by simp) (mem_univ _) (mem_univ _)

end Mott.Wind
