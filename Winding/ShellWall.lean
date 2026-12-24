module

public import Winding.ShellTrace

/-! # A thickened interior whose entire exterior boundary passes both tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}

def clean (ℓ : Layout H) (A E : Point → Prop) (x : Point) :=
  closeReady ℓ A x ∧ closeReady ℓ E x

def leak (G : Point → Prop) (x y : Point) := Near 1 x y ∧ ¬G y
def barrier (p : Point) (R : ℕ) (x : Point) : ℕ := if Near R p x then 1 else 0
def inner (G : Point → Prop) (p : Point) (R : ℕ) (x : Point) :=
  Road.level (leak G) (fun _ => 0) (barrier p R) 0 x ≠ 0

theorem inner_close (h : inner G p R x) : Near R p x := by
  by_contra hh
  exact h (Nat.eq_zero_of_le_zero ((Road.ceiling _ _ _ _ _).trans_eq (ite_eq_right hh)))

theorem wall_good (h : inner G p R x) (hy : Near 1 x y) (hn : ¬inner G p R y) : G y := by
  by_contra he
  unfold inner at hn
  have hi := Road.one_step (fun _ => 0) (barrier p R) 0
    (show leak G x y from ⟨hy,he⟩)
  rw [not_not.mp hn] at hi
  exact h (Nat.eq_zero_of_le_zero hi)

variable {f : ℕ → Point}

theorem leak_span (hf : Road.Reduced (leak G) f n) (hj : j ≤ n) (hi : k ≤ j) :
    Near (j-k) (f k) (f j) := by
  induction j, hi using Nat.le_induction with
  | base => exact Near.refl _ _
  | succ i hi ih =>
    rw [show i+1-k = i-k+1 by omega]
    exact (ih (by omega)).trans (hf.moves i hj).1

theorem leak_trace (hf : Road.Reduced (leak G) f n) (hm : m ≤ n) :
    Trace (fun i => f (i+1)) (range m) := by
  constructor
  · intro i hi j hj l h₁ h₂
    rw [mem_range] at hi hj
    rcases le_total (i+1) (j+1) with h|h
    · exact (leak_span hf (by omega) h).mono (by omega)
    exact (leak_span hf (by omega) h).symm.mono (by omega)
  intro i hi j hj he
  rw [mem_range] at hi hj
  by_contra! hn
  refine hf.skips (j+1) (i+1) (by omega) (by omega) ⟨?_,(hf.moves i (by omega)).2⟩
  rw [he]
  exact Near.refl _ _

theorem inner_full (hb : 32768 ≤ ℓ.b) (ha : calm ℓ A) (he : calm ℓ E)
    (hc : lineClear ℓ A p m R) (hc' : lineClear ℓ E p m R)
    (hm : m ≤ ℓ.n) (hi : ball (R+1) p ⊆ ℓ.blocks)
    (hr : r+chunk ℓ.b m ≤ R) (hx : Near r p x) : inner (clean ℓ A E) p R x := by
  intro hn
  obtain ⟨f,l,hf,hl,hs⟩ := Road.route (leak (clean ℓ A E)) (fun _ => 0) (barrier p R) 0 x
  rw [hn,zero_mul,zero_add] at hs
  have hu : ¬Near R p (f l) := by
    intro h
    simp [barrier,h] at hs
  have hd : ∀ i ≤ l, Near (r+i) p (f i) := by
    intro i hi
    have h := leak_span hl hi (Nat.zero_le i)
    rw [hf,Nat.sub_zero] at h
    exact hx.trans h
  have hj : chunk ℓ.b m ≤ l := by
    by_contra! h
    exact hu ((hd l le_rfl).mono (by omega))
  obtain ⟨i,hi,h₁⟩ := hit hb ha he hc hc' hm hi (leak_trace hl hj)
    (fun i hi => (hd _ (by omega)).mono (by omega))
  exact (hl.moves i (by omega)).2 h₁

end Mott.Wind.Shell
