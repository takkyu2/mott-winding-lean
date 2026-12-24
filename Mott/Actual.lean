module

public import Mott.Sample
public import Mott.Contact
public import Mott.Gain

/-! # The joint canonical law and a finite-volume lower-bound criterion -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {p n m : ℕ}

variable {S : Type} [Fintype S] [DecidableEq S] {K : ℕ} {hp : p ≤ K}
  {z : Film S K n m} {π : Reel p n m}


abbrev RoutedFilm (S : Type) (K p n m : ℕ) := Film S K n m × Reel p n m

variable {B : Matrix S S ℝ} {h t w r : ℝ} {L : ℕ}

theorem canon_shift (hz : p = Fintype.card S) (B : Matrix S S ℝ) (h k t : ℝ) (z : Film S K n m) :
    canonW p B k t z = canonW p B h t z := by
  rw [canonW,canonW]
  split
  next he => rw [closed_shift B h k,(excess_zero z).mpr (he.trans hz)]; simp
  rfl

def actual (hp : p ≤ K) (n m : ℕ) (h : ℝ) (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) :
    Weighted (RoutedFilm S K p n m) :=
  (fixedLaw K n m p h hb ht).unit.joint fun z => (spool hp z).positive

theorem actual_eval (hp : p ≤ K) (h : ℝ) (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (F : RoutedFilm S K p n m → ℝ) :
    (actual hp n m h hb ht).eval F =
      (fixedLaw K n m p h hb ht).eval (fun z => (spool hp z).eval (fun π => F (z,π))) /
      (fixedLaw K n m p h hb ht).total := by
  simp only [actual,Weighted.joint_eval,Weighted.positive_eval,Weighted.unit_eval]

theorem actual_mem {hb : ∀ x y, 0 ≤ B x y} {ht : 0 ≤ t} :
    (z,π) ∈ (actual hp n m h hb ht).dom ↔ canonW p B h t z ≠ 0 ∧ (spool hp z).w π ≠ 0 := by
  rw [actual,Weighted.mem_joint]
  have hi {A : Type} [Fintype A] (x : A) (f : A → ℝ) :
      x ∈ univ.filter (fun y => f y ≠ 0) ↔ f x ≠ 0 := by simp
  exact and_congr (hi z (canonW p B h t)) (hi π (spool hp z).w)

theorem actual_total (hp : p ≤ K) (h : ℝ) (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t)
    (hZ : 0 < (fixedLaw K n m p h hb ht).total) :
    (actual hp n m h hb ht).total = 1 := by
  rw [actual,Weighted.joint_total,Weighted.unit_total _ hZ]
  intro x _; rw [Weighted.positive_total,spool_total]

theorem actual_pair (hp : p ≤ K) (n m : ℕ) (h w : ℝ) (hb : ∀ x y, 0 ≤ B x y)
    (ht : 0 ≤ w / ((n+1:ℕ):ℝ)) :
    (actual hp n m h hb ht).eval (fun q => pair (turn q.2)) =
      pairTrace (mesh p (m+1) (n+1) h w B) / symTrace (mesh p (m+1) (n+1) h w B) := by
  rw [actual_eval,fixed_eval,reel_pair hp,fixed_total hp]

/-- A choice of absorbers and auxiliary draws independent of the actual wiring given the film. -/
structure Sampling (S : Type) (K p n m : ℕ) where
  absorb : Film S K n m → Finset (Port p n m)
  sample : Film S K n m → Weighted (Finset (Port p n m))

namespace Sampling
variable (A : Sampling S K p n m) {c d M a : ℝ}

def Good (c d M : ℝ) (z : Film S K n m) :=
  (∀ T ∈ (A.sample z).dom, T ⊆ univ.image (sectionAt (0,0))) ∧
  (∀ i, (A.sample z).event (fun T => sectionAt (0,0) i ∈ T) * p ≤ c * M) ∧
  (∀ T ∈ (A.sample z).dom, (T.card : ℝ) ≤ M) ∧
  ((A.absorb z).card : ℝ) ≤ d * M

def localPairs (q : RoutedFilm S K p n m) := (A.sample q.1).eval fun T => collisions (dial q.2) T

def localReturns (q : RoutedFilm S K p n m) := (A.sample q.1).eval fun T =>
  (returns (dial q.2) (T ∪ A.absorb q.1) T : ℝ)

omit [Fintype S] [DecidableEq S] in
theorem bound (Q : Weighted (RoutedFilm S K p n m)) (ht : Q.total = 1)
    (hn : 2 ≤ p) (hc : 0 < c) (hd : 0 < d) (hm : 0 < M) (ha : 0 < a)
    (hG : ∀ q ∈ Q.dom, A.Good c d M q.1)
    (hl : (c*d*M^2) * a ≤ Q.eval A.localPairs - M * Q.eval A.localReturns) :
    a^2 ≤ Q.eval (fun q => pair (turn q.2)) + 1 / (p:ℝ) := by
  let g := fun q : RoutedFilm S K p n m =>
    (A.sample q.1).eval fun T => gain M (dial q.2) T (A.absorb q.1)
  refine gain_pair Q (g := g) (b := c*d*M^2) ht ha (by positivity) ?_ ?_
  · intro q hq
    obtain ⟨hu,hp,hk,he⟩ := hG q hq
    exact gain_bound (A.sample q.1) (draw := id) (dial_section q.2) hn hc.le hm.le hd.le
      hu hp hk he ha
  simp only [g,gain,Weighted.eval_sub,Weighted.eval_mul]
  exact hl

end Sampling
end Mott
