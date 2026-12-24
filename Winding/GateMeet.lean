module

public import Winding.Interlace

/-! # An oriented contact and its behavior under joining the adjacent cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}

variable {C₀ : Finset α} (n : Finset α → Finset α → ℝ)
def Meets (i : ι) (A B : Finset α) :=
  (D.left i ∈ A ∧ D.right i ∈ B) ∨ (D.right i ∈ A ∧ D.left i ∈ B)

def skewAt (i : ι) (A B : Finset α) :=
  flag (D.left i ∈ A) * flag (D.right i ∈ B) - flag (D.left i ∈ B) * flag (D.right i ∈ A)

omit [Fintype ι] [Fintype α] in
theorem meets_symm (h : Meets D i A B) : Meets D i B A :=
  h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

omit [Fintype α] in
theorem meets_gate (h : Meets D i A B) : i ∈ gates D (A ∪ B) := by
  rw [mem_gates]
  rcases h with ⟨hl,hr⟩|⟨hr,hl⟩
  · exact ⟨mem_union_left _ hl,mem_union_right _ hr⟩
  exact ⟨mem_union_right _ hl,mem_union_left _ hr⟩

omit [Fintype ι] [Fintype α] in
theorem skew_zero (h : ¬ Meets D i A B) : skewAt D i A B = 0 := by
  have hl : ¬(D.left i ∈ A ∧ D.right i ∈ B) := fun hh => h (.inl hh)
  have hr : ¬(D.left i ∈ B ∧ D.right i ∈ A) := fun hh => h (.inr hh.symm)
  simp only [skewAt,flag]
  split_ifs <;> first | ring1 | tauto

omit [Fintype ι] [Fintype α] in
theorem skew_left (hd : Disjoint A B) (hl : D.left i ∈ A) (hr : D.right i ∈ B) :
    skewAt D i A B = 1 := by
  simp [skewAt,flag,hl,hr,disjoint_left.mp hd hl]

omit [Fintype ι] [Fintype α] in
theorem skew_right (hd : Disjoint A B) (hr : D.right i ∈ A) (hl : D.left i ∈ B) :
    skewAt D i A B = -1 := by
  simp [skewAt,flag,hl,hr,disjoint_left.mp hd hr]

omit [Fintype ι] in
theorem contact_join (ha : A ∈ loops (D.run a)) (hb : B ∈ loops (D.run a)) (hn : A ≠ B)
    (hi : Meets D i A B) : A ∪ B ∈ loops (D.run (turn i a)) := by
  have hh : SplitAt D (D.run a) i ∧ spanAt D (D.run a) i = A ∪ B := by
    rcases hi with ⟨hl,hr⟩|⟨hr,hl⟩
    · refine ⟨fun h => hn ((identify ha hl).symm.trans ((loop_eq h).trans (identify hb hr))),?_⟩
      rw [spanAt,identify ha hl,identify hb hr]
    refine ⟨fun h => hn ((identify ha hr).symm.trans ((loop_eq h.symm).trans (identify hb hl))),?_⟩
    rw [spanAt,identify ha hr,identify hb hl,union_comm]
  rw [← hh.2]
  exact join_whole D hh.1

theorem contact_increment (hD : D.Built) (hn : Skew n)
    (ha : A ∈ loops (D.run a)) (hb : B ∈ loops (D.run a)) (hne : A ≠ B)
    (hi : Meets D i A B) :
    increment D n (A ∪ B) (turn i a) i = skewAt D i A B * n A B := by
  have hd : Disjoint A B := disjoint_left.mpr fun _ hx hy =>
    hne ((identify ha hx).symm.trans (identify hb hy))
  rw [cut_incr D n hD hn (contact_join D ha hb hne hi) (meets_gate D hi),turn_twice]
  rcases hi with ⟨hl,hr⟩|⟨hr,hl⟩
  · rw [identify ha hl,identify hb hr,skew_left D hd hl hr,one_mul]
  rw [identify ha hr,identify hb hl,skew_right D hd hr hl,neg_one_mul,hn B]

end Mott.Wind.Probe
