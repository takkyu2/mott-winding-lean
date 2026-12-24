module

public import Mott.Threads

/-! # All gates launched in one layer have disjoint logical inputs -/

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

variable {v : Port p n m}


omit [NeZero p] in
theorem stays (hi : B.Covers i s.1.1 (B.chart.site s)) :
    B.Ends i (B.chart.dest s) := by
  have h := hi.2.2
  rw [(B.column rfl hi).2,Trip.sendTo]
  split
  · exact .inr rfl
  split
  · exact .inl rfl
  exact h

theorem stays_layer (hπ : B.chart.Follows π) (hi : B.Input i s)
    (ht : s.1.1 = t.1) (hs : serial s.1 ≤ serial t) :
    B.Ends i (B.chart.site (carry π s t)) := by
  refine interval_induction (A := fun u => B.Ends i (B.chart.site (carry π s u)))
    hs ?_ ?_
  · rw [carry_start]; exact (B.input_iff.mp hi).2
  intro u h₁ h₂ ih
  rw [carry_step _ _ (serial_bound h₂),hπ]
  apply B.stays
  have hu := le_antisymm ((layer_le_of_serial h₂.le).trans_eq ht.symm) (layer_le_of_serial h₁)
  have hx := B.input_cell hi
  exact ⟨hx.1.trans_eq hu.symm,hu.trans_le hx.2.1,ih⟩

theorem ordered_unique (hπ : B.chart.Follows π) (hi : B.Input i s) (hj : B.Input j v)
    (ht : s.1.1 = v.1.1) (he : past π s = past π v) (hs : serial s.1 ≤ serial v.1) :
    i = j := by
  have hh := B.stays_layer hπ hi ht hs
  have hu : carry π s v.1 = v := by rw [carry,he]; exact carry_start π v
  rw [hu] at hh
  have hx := B.input_cell hi
  exact B.exclusive ⟨hx.1.trans_eq ht,ht.symm.trans_le hx.2.1,hh⟩ (B.input_cell hj)

theorem name_unique (hπ : B.chart.Follows π) (hi : B.Input i s) (hj : B.Input j v)
    (ht : s.1.1 = v.1.1) (he : past π s = past π v) : i = j ∧ s = v := by
  have hh : i = j := by
    rcases le_total (serial s.1) (serial v.1) with h|h
    · exact B.ordered_unique hπ hi hj ht he h
    exact (B.ordered_unique hπ hj hi ht.symm he.symm h).symm
  subst j
  have hv := (B.input_iff.mp hi).1.trans (B.input_iff.mp hj).1.symm
  exact ⟨rfl,carry_inj (π := π) (t := s.1) hv (by rw [carry,carry,he])⟩

def trial (i : B.Mark) := i.val.1

def source (π : Reel p n m) (i : B.Mark) := past π (B.left i)
def sink (π : Reel p n m) (i : B.Mark) := past π (B.right i)

theorem source_at (ha : B.Aligned π) (i : B.Mark) (hx : B.Regular (B.path i).x) :
    B.source π i = B.name (B.path i).x := by
  have he : markPort π (B.path i).a (B.name (B.path i).x) = B.left i :=
    B.start_name ha hx (.inl rfl)
  rw [source,← he]; simp [past,markPort]

theorem sink_at (ha : B.Aligned π) (i : B.Mark) (hx : B.Regular (B.path i).y) :
    B.sink π i = B.name (B.path i).y := by
  have he : markPort π (B.path i).a (B.name (B.path i).y) = B.right i :=
    B.start_name ha hx (.inr rfl)
  rw [sink,← he]; simp [past,markPort]

def leads (B : Book τ L K n m p d) {π : Reel p n m} (hπ : B.chart.Follows π) :
    Pairs B.Mark (τ × Fin p) where
  left i := (B.trial i,B.source π i)
  right i := (B.trial i,B.sink π i)
  first := by
    intro i j he
    exact (B.name_unique hπ (s := B.left i) (v := B.left j) (i := i) (j := j)
      (.inl rfl) (.inl rfl) (congrArg (fun z : τ × Fin p => B.cal.layer z.1) he) (congrArg (@Prod.snd τ (Fin p)) he)).1
  second := by
    intro i j he
    exact (B.name_unique hπ (s := B.right i) (v := B.right j) (i := i) (j := j)
      (.inr rfl) (.inr rfl) (congrArg (fun z : τ × Fin p => B.cal.layer z.1) he) (congrArg (@Prod.snd τ (Fin p)) he)).1
  separate := by
    intro i j he
    obtain ⟨h₁,h₂⟩ := B.name_unique hπ (s := B.left i) (v := B.right j) (i := i) (j := j)
      (.inl rfl) (.inr rfl) (congrArg (fun z : τ × Fin p => B.cal.layer z.1) he) (congrArg (@Prod.snd τ (Fin p)) he)
    subst j; exact B.input_ne i h₂

end Book
end Mott
