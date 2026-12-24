module

public import Winding.Turn

/-! # Increment at a gate after cutting one cycle into two -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}

def SplitAt (f : Perm α) (i : ι) :=
  ¬ f.SameCycle (D.left i) (D.right i)

def spanAt (f : Perm α) (i : ι) :=
  loop f (D.left i) ∪ loop f (D.right i)

omit [Fintype ι] in
theorem span_flip (a : Toss ι) (i : ι) :
    spanAt D (D.run (turn i a)) i = spanAt D (D.run a) i :=
  (loop_change (turn_at D i a)).symm

theorem span_whole (hf : T ∈ loops f) (hi : i ∈ gates D T) :
    spanAt D f i = T := by
  obtain ⟨hl,hr⟩ := (mem_gates D).mp hi
  rw [spanAt,identify hf hl,identify hf hr,union_idempotent]

theorem cut_apart (hb : D.Built) (hf : T ∈ loops (D.run a)) (hi : i ∈ gates D T) :
    SplitAt D (D.run (turn i a)) i := by
  obtain ⟨hl,hr⟩ := (mem_gates D).mp hi
  exact separate_flip (turn_at D i a) (hb.separate i i)
    (mem_loop.mp (by rw [identify hf hl]; exact hr))

omit [Fintype ι] in
theorem join_whole (hs : SplitAt D (D.run a) i) :
    spanAt D (D.run a) i ∈ loops (D.run (turn i a)) := by
  rw [spanAt,← loop_join (turn_at D i a) hs]
  exact listed _ _

def Skew (n : Finset α → Finset α → ℝ) := ∀ A B, n A B = -n B A

variable (n : Finset α → Finset α → ℝ)

def value (T : Finset α) (f : Perm α) (x : α) :=
  n (loop f x) (T \ loop f x) / 2

def increment (T : Finset α) (a : Toss ι) (i : ι) :=
  difference D (value n T (D.run (turn i a))) i

theorem value_fixed (f : Perm α) (T : Finset α) (z : α) :
    value n T f (f z) = value n T f z := by
  unfold value
  rw [loop_eq (show f.SameCycle z (f z) from Perm.sameCycle_apply_right.mpr .rfl)]

omit [Fintype α] in
theorem sdiff_ab (hd : Disjoint A B) : (A ∪ B) \ A = B := by
  ext x
  rw [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_left.mp hd.symm h⟩⟩

theorem value_diff (hn : Skew n) (hs : ¬ f.SameCycle x y) (ht : T = loop f x ∪ loop f y) :
    value n T f x - value n T f y = n (loop f x) (loop f y) := by
  have hd := loops_disjoint hs
  simp only [value,ht,sdiff_ab hd,show (loop f x ∪ loop f y) \ loop f y = loop f x
    by rw [union_comm,sdiff_ab hd.symm]]
  rw [hn (loop f y)]
  ring

theorem cut_incr (hb : D.Built) (hn : Skew n) (hf : T ∈ loops (D.run a)) (hi : i ∈ gates D T) :
    increment D n T a i =
      n (loop (D.run (turn i a)) (D.left i)) (loop (D.run (turn i a)) (D.right i)) :=
  value_diff n hn (cut_apart D hb hf hi) ((span_flip D a i).trans (span_whole D hf hi)).symm

theorem span_gates (f : Perm α) (i : ι) : i ∈ gates D (spanAt D f i) :=
  (mem_gates D).mpr ⟨mem_union_left _ (own _ _),mem_union_right _ (own _ _)⟩

end Mott.Wind.Probe
