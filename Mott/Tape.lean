module

public import Mott.Segment

/-! # Occupation histories at all sites with the exact global sector constraint -/

@[expose] public section
noncomputable section

open Classical Finset Matrix
namespace Mott

variable {S A : Type} [Fintype S] {K n m p : ℕ}

abbrev Join (S : Type) := (S → ℕ) → (S → ℕ) → ℝ

def glue (v u : S → ℕ) : ℝ := if v = u then 1 else 0

def openJoin [DecidableEq S] (a b : S) (v u : S → ℕ) : ℝ :=
  if ∀ x, u x + (if a = x then 1 else 0) = v x + (if b = x then 1 else 0)
    then v a else 0

theorem Record.one_sum {R : Record S A} (h : R.Preserves) (p : ℕ) (a : A) (g : Join S) :
    (∑ u : Occ S p, ∑ v : Occ S p,
      (if R.first a = u.val ∧ R.last a = v.val then R.wt a else 0) * g v.val u.val) =
      if ∑ x, R.first a x = p then R.wt a * g (R.last a) (R.first a) else 0 := by
  by_cases hw : R.wt a = 0
  · simp [hw]
  by_cases he : ∑ x, R.first a x = p
  · let u : Occ S p := ⟨R.first a,he⟩
    let v : Occ S p := ⟨R.last a,(h a hw).trans he⟩
    rw [sum_eq_single u, sum_eq_single v]
    · simp [u, v, he]
    · intro y _ hy
      have he' : R.last a ≠ y.val := fun e => hy (Subtype.ext e.symm)
      simp [he']
    · simp
    · intro y _ hy
      have he' : R.first a ≠ y.val := fun e => hy (Subtype.ext e.symm)
      simp [he']
    · simp
  · have hn (u : Occ S p) : R.first a ≠ u.val := fun h => he (by rw [h]; exact u.2)
    simp [he, hn]

theorem Record.trace_join [Fintype A] {R : Record S A} (h : R.Preserves) (p : ℕ) (g : Join S) :
    trace (R.kernel p * Matrix.of (fun v u : Occ S p => g v.val u.val)) =
      ∑ a, if ∑ x, R.first a x = p then R.wt a * g (R.last a) (R.first a) else 0 := by
  simp_rw [← Record.one_sum h p _ g]
  simp only [trace, diag_apply, Matrix.mul_apply, kernel, of_apply, sum_mul]
  rw [sum_comm (s := (univ : Finset A))]
  exact sum_congr rfl fun u _ => sum_comm

variable [DecidableEq S]

abbrev Tape (S : Type) (K n : ℕ) := Fin (n+1) → Draw S K
abbrev Film (S : Type) (K n m : ℕ) := Fin (m+1) → Tape S K n

def micro (K : ℕ) (B : Matrix S S ℝ) (h t : ℝ) : Record S (Draw S K) :=
  ⟨input, arrive, drawWeight B h t⟩

def strip (K n : ℕ) (B : Matrix S S ℝ) (h t : ℝ) : Record S (Tape S K n) :=
  (micro K B h t).block n

def period (K n m : ℕ) (B : Matrix S S ℝ) (h t : ℝ) : Record S (Film S K n m) :=
  (strip K n B h t).block m

theorem micro_preserves (K : ℕ) (B : Matrix S S ℝ) (h t : ℝ) :
    (micro K B h t).Preserves := fun z _ => conserve_draw z

theorem micro_kernel (hp : p ≤ K) (B : Matrix S S ℝ) (h t : ℝ) :
    (micro K B h t).kernel p = forgetWire (slice p h B t) := by
  ext u v
  exact (forgetWire_draw B h t u v hp).symm

theorem period_kernel (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h t : ℝ) :
    (period K n m B h t).kernel p = (forgetWire (slice p h B t) ^ (n+1)) ^ (m+1) := by
  have hh := micro_preserves K B h t
  rw [period, strip, Record.kernel_block (hh.block _), Record.kernel_block hh, micro_kernel hp]

def filmSum (K n m p : ℕ) (B : Matrix S S ℝ) (h t : ℝ) (g : Join S) : ℝ :=
  let R := period K n m B h t
  ∑ z, if ∑ x, R.first z x = p then R.wt z * g (R.last z) (R.first z) else 0

theorem filmSum_eq (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h t : ℝ) (g : Join S) :
    filmSum K n m p B h t g =
    trace ((forgetWire (slice p h B t) ^ (n+1)) ^ (m+1) *
      Matrix.of (fun v u : Occ S p => g v.val u.val)) := by
  rw [← period_kernel hp]
  exact (Record.trace_join (((micro_preserves K B h t).block n).block m) p g).symm

theorem filmSum_glue (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h w : ℝ) :
    filmSum K n m p B h (w / ((n+1:ℕ):ℝ)) glue =
      symTrace (mesh p (m+1) (n+1) h w B) := by
  rw [filmSum_eq hp, forgetWire_mesh]
  have he : Matrix.of (fun v u : Occ S p => glue v.val u.val) = 1 := by
    ext v u
    have eq : v.val = u.val ↔ v = u := ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
    simp only [of_apply, glue, eq, Matrix.one_apply]
  rw [he, Matrix.mul_one]

theorem filmSum_insert (hp : p ≤ K) (n m : ℕ) (B : Matrix S S ℝ) (h w : ℝ) (a b : S) :
    filmSum K n m p B h (w / ((n+1:ℕ):ℝ)) (openJoin a b) =
      symTrace (mesh p (m+1) (n+1) h w B * move p a b) := by
  rw [filmSum_eq hp, forgetWire_open]
  have he : Matrix.of (fun v u : Occ S p => openJoin a b v.val u.val) =
      forgetWire (move p a b) := by
    ext v u
    simp [forgetWire_move, openJoin, Moves, number]
    congr 1
  rw [he]

end Mott
