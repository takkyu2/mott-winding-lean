module

public import Mott.CycleVector

/-! # Density difference and neighboring normalized cycle vectors in mean square -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {k m : ℕ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S} {Z η α : ℝ}

def scarcity (Q : Weighted (Tip S p × ι)) (k : ℕ) (A : ι → Weighted S) :=
  Q.eval fun z => 1 - z.1.density k (A z.2)

def covMass (Q : Weighted (Tip S p × ι)) (k m : ℕ) (Z : ℝ) (A C : ι → Weighted S) :=
  Q.eval fun z => z.1.scaled k m Z (A z.2) (C z.2)

def gapOK (Q : Weighted (Tip S p × ι)) (k m : ℕ) (Z η : ℝ) (A B : ι → Weighted S) :=
  |Q.eval (fun z => z.1.normGap k m Z (A z.2) (B z.2))| ≤ η

structure Settled (Q : Weighted (Tip S p × ι)) (k m : ℕ) (Z η : ℝ)
    (A : ι → Weighted S) : Prop where
  total : ∀ i, (A i).total = 1
  poor : Q.eval (fun z => z.1.poor k Z (A z.2)) ≤ η
  early : Q.eval (fun z => z.1.early k (A z.2) (A z.2)) ≤ η
  above : |Q.eval (fun z => z.1.gap k (A z.2) (A z.2))| ≤ η
  below : |Q.eval (fun z => z.1.gap m (A z.2) (A z.2))| ≤ η
  scaled : gapOK Q k m Z η A A

namespace Settled

theorem levels (ha : Settled Q k m Z η A) (h : m ≤ k) :
    Q.eval (fun z => (z.1.density m (A z.2) - z.1.density k (A z.2))^2) ≤ 4*η := by
  refine (Q.eval_mono fun z _ => z.1.two_levels h (A z.2)).trans ?_
  rw [Q.eval_sub,Q.eval_add,Q.eval_mul]
  linarith only [ha.early,(abs_le.mp ha.above).2,(abs_le.mp ha.below).1]

theorem normalized (ha : Settled Q k m Z η A) (h : m ≤ k) (hz : 1 ≤ Z) :
    Q.eval (fun z => (1 - z.1.fraction k m Z (A z.2))^2) ≤ 5*Z^2*η := by
  refine (Q.eval_mono fun z _ => z.1.fraction_sq h (zero_lt_one.trans_le hz) (A z.2)).trans ?_
  rw [Q.eval_add,Q.eval_mul]
  have hn := (abs_nonneg _).trans ha.above
  have hu := mul_le_mul_of_nonneg_left (ha.levels h) (sq_nonneg Z)
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hz (n := 2)) hn
  linarith only [ha.poor,hu,hh]

theorem adjacent (ha : Settled Q k m Z η A) (hb : Settled Q k m Z η B)
    (hg : gapOK Q k m Z η A B) (h : m ≤ k) (hz : 1 ≤ Z) (hq : Q.total = 1)
    (hp : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (C : ι → Weighted S) :
    |covMass Q k m Z A C - covMass Q k m Z B C| ≤ α := by
  refine Q.eval_cs hq ?_ hp
  have hu := Q.eval_mono fun z _ => z.1.compare h (zero_lt_one.trans_le hz) (A z.2) (B z.2) (C z.2)
  simp only [Q.eval_mul,Q.eval_sub,Q.eval_add] at hu
  have hn := (abs_nonneg _).trans ha.above
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hz (n := 2)) hn
  linarith only [hu,ha.normalized h hz,hb.normalized h hz,hh,he,
    (abs_le.mp ha.scaled).2,(abs_le.mp hb.scaled).2,(abs_le.mp hg).1]

theorem diagonal (ha : Settled Q k m Z η A)
    (hz : 1 ≤ Z) (hq : Q.total = 1) :
    1/2 - η/2 - scarcity Q k A ≤ covMass Q k m Z A A := by
  have hu : Q.eval (fun z => 2*z.1.density k (A z.2) - 1) ≤
      Q.eval (fun z => z.1.fraction k m Z (A z.2) * z.1.fraction k m Z (A z.2)) := by
    refine Q.eval_mono fun z _ => ?_
    nlinarith only [z.1.fraction_ge k m hz (ha.total z.2),sq_nonneg (1-z.1.fraction k m Z (A z.2))]
  have hh := (abs_le.mp ha.scaled).1
  simp only [Tip.normGap,Q.eval_sub,Q.eval_mul,Q.const_eval hq] at hu hh
  rw [scarcity,Q.eval_sub,Q.const_eval hq,covMass]
  linarith only [hu,hh]

theorem recovered (ha : Settled Q k m Z η A) (hb : Settled Q k m Z η B)
    (h : m ≤ k) (hz : 1 ≤ Z) (hq : Q.total = 1)
    (hc : |covMass Q k m Z A A - covMass Q k m Z B A| ≤ α) :
    1/2 - η/2 - α - 2*scarcity Q k A - scarcity Q k B ≤
      Q.eval (fun z => z.1.cross k (A z.2) (B z.2)) := by
  have hu := Q.eval_mono fun z _ => z.1.restore h hz (ha.total z.2) (hb.total z.2)
  rw [Q.eval_sub,Q.eval_add] at hu
  have ht : covMass Q k m Z B A = covMass Q k m Z A B :=
    Q.eval_congr fun z _ => z.1.scaled_symm k m Z (B z.2) (A z.2)
  rw [ht] at hc
  have hd := ha.diagonal hz hq
  unfold covMass scarcity at *
  linarith only [hu,(abs_le.mp hc).2,hd]

end Settled
end Mott
