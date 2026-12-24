module

public import Mott.Seats
public import Mott.Contact

/-! # The two physical inputs of every registered contact -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]

namespace Book
variable (B : Book τ L K n m p d) {x y : Site L} {t u : Stamp n m}
  {l : Fin (m+1)} {π : Reel p n m}

variable [NeZero p] {i j : B.Mark} {s : Port p n m}


omit [NeZero p] in
theorem count_at (hi : B.Covers i t.1 x) :
    input (atTime B.z t) x = (B.path i).count t x := by
  rw [input,B.at_row i hi]; rfl

omit [NeZero p] in
theorem column (hs : B.chart.site s = x) (hi : B.Covers i s.1.1 x) :
    B.rank s < (B.path i).count s.1 x ∧
    B.chart.dest s = (B.path i).sendTo s.1 x (B.rank s) := by
  obtain ⟨h₁,h₂⟩ := B.by_rank hs (B.at_row (t := s.1) i hi)
  exact ⟨h₁,h₂⟩

omit [NeZero p] in
theorem launch_one (i : B.Mark) (hx : x = (B.path i).x ∨ x = (B.path i).y) :
    input (atTime B.z (B.path i).a) x = 1 := by
  rw [B.count_at (B.covers_at i hx),Trip.count_a]

omit [NeZero p] in
theorem launch_dest (i : B.Mark) (ht : s.1 = (B.path i).a)
    (hx : B.chart.site s = (B.path i).x ∨ B.chart.site s = (B.path i).y) :
    B.chart.dest s = (B.path i).y := by
  have hh : B.Covers i s.1.1 (B.chart.site s) := by rw [ht]; exact B.covers_at i hx
  obtain ⟨h₁,h₂⟩ := B.column rfl hh
  rw [ht,Trip.count_a] at h₁
  have hn : (B.path i).a ≠ (B.path i).b :=
    fun he => (B.later i).ne (congrArg serial he)
  rw [h₂,ht,show B.rank s = 0 by omega,Trip.sendTo]
  rcases hx with hx|hx <;> simp [hn,hx]

def left (i : B.Mark) := B.atSeat (B.path i).a (B.path i).x
def right (i : B.Mark) := B.atSeat (B.path i).a (B.path i).y

@[simp] theorem left_time (i : B.Mark) : (B.left i).1 = (B.path i).a := rfl
@[simp] theorem right_time (i : B.Mark) : (B.right i).1 = (B.path i).a := rfl

@[simp] theorem left_site (i : B.Mark) : B.chart.site (B.left i) = (B.path i).x :=
  B.seat_site (show 0 < input (atTime B.z (B.path i).a) (B.path i).x by
    rw [B.launch_one i (.inl rfl)]; decide)

@[simp] theorem right_site (i : B.Mark) : B.chart.site (B.right i) = (B.path i).y :=
  B.seat_site (show 0 < input (atTime B.z (B.path i).a) (B.path i).y by
    rw [B.launch_one i (.inr rfl)]; decide)

def Input (i : B.Mark) (s : Port p n m) := s = B.left i ∨ s = B.right i

theorem input_iff : B.Input i s ↔ s.1 = (B.path i).a ∧
    (B.chart.site s = (B.path i).x ∨ B.chart.site s = (B.path i).y) := by
  constructor
  · rintro (rfl|rfl) <;> simp
  rintro ⟨ht,h|h⟩
  · exact .inl (B.seat_unique ht h (B.launch_one i (.inl rfl)))
  exact .inr (B.seat_unique ht h (B.launch_one i (.inr rfl)))

theorem input_cell (hi : B.Input i s) : B.Covers i s.1.1 (B.chart.site s) := by
  obtain ⟨ht,hx⟩ := B.input_iff.mp hi
  rw [ht]; exact B.covers_at i hx

theorem input_ne (i : B.Mark) : B.left i ≠ B.right i := by
  intro h
  apply (B.valid i).diff
  rw [← B.left_site i,← B.right_site i,h]

theorem input_unique (hi : B.Input i s) (hj : B.Input j s) : i = j :=
  B.exclusive (B.input_cell hi) (B.input_cell hj)

def contacts (B : Book τ L K n m p d) : Contacts B.Mark B.chart where
  left := B.left
  right := B.right
  first := fun i j h => B.input_unique (s := B.left i) (.inl rfl) (.inl h)
  second := fun i j h => B.input_unique (s := B.right i) (.inr rfl) (.inr h)
  separate i j he := by
    have h : i = j := B.input_unique (s := B.left i) (.inl rfl) (.inr he)
    subst j; exact B.input_ne i he
  simultaneous _ := rfl
  meeting i := (B.launch_dest i (B.left_time i) (.inl (B.left_site i))).trans
    (B.launch_dest i (B.right_time i) (.inr (B.right_site i))).symm

end Book
end Mott
