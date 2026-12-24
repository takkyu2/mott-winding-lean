module

public import Winding.FindFork

/-! # Summing over ordered triples with a designated centre -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}


variable {C₀ E : Finset α} (n : Finset α → Finset α → ℝ)


abbrev Trio (α : Type) := Finset α × Finset α × Finset α

def atThree (f : Perm α) (T : Finset α) (t : Trio α) :=
  Three f t.1 t.2.1 t.2.2 ∧ T = t.1 ∪ t.2.1 ∪ t.2.2

def forkAt (f : Perm α) (T : Finset α) (i j : ι) (t : Trio α) :=
  atThree f T t ∧ Meets D i t.1 t.2.1 ∧ Meets D j t.1 t.2.2

def triSum (f : Perm α) (T : Finset α) (F : Finset α → Finset α → Finset α → ℝ) :=
  ∑ t : Trio α, if atThree f T t then F t.1 t.2.1 t.2.2 else 0

omit [Fintype ι] in
theorem span_contact (ha : A ∈ loops f) (hb : B ∈ loops f) (hi : Meets D i A B) :
    spanAt D f i = A ∪ B := by
  rcases hi with ⟨hl,hr⟩|⟨hr,hl⟩
  · rw [spanAt,identify ha hl,identify hb hr]
  rw [spanAt,identify ha hr,identify hb hl,union_comm]

omit [Fintype ι] in
theorem fork_shapes {t : Trio α} (ht : forkAt D f T i j t) :
    spanAt D f i ∩ spanAt D f j = t.1 ∧ spanAt D f i \ t.1 = t.2.1 ∧
    spanAt D f j \ t.1 = t.2.2 := by
  obtain ⟨⟨h,_⟩,hi,hj⟩ := ht
  rw [span_contact D h.a h.b hi,span_contact D h.a h.c hj,
    sdiff_ab h.left,sdiff_ab h.right]
  refine ⟨?_,rfl,rfl⟩
  ext x
  simp only [mem_inter,mem_union]
  exact ⟨fun hs => hs.1.elim id (fun hx => hs.2.resolve_right (disjoint_left.mp h.outer hx)),
    fun hx => ⟨.inl hx,.inl hx⟩⟩

omit [Fintype ι] in
theorem fork_unique {t u : Trio α} (ht : forkAt D f T i j t) (hu : forkAt D f T i j u) :
    t = u := by
  obtain ⟨a,b,c⟩ := fork_shapes D ht
  obtain ⟨p,q,r⟩ := fork_shapes D hu
  have he := a.symm.trans p
  rw [he] at b c
  exact Prod.ext he (Prod.ext (b.symm.trans q) (c.symm.trans r))

omit [Fintype ι] in
theorem separate_gates {t : Trio α} (ht : forkAt D f T i j t) : i ≠ j := by
  intro he
  obtain ⟨_,b,c⟩ := fork_shapes D ht
  rw [he] at b
  exact ht.1.1.bc (b.symm.trans c)

theorem fork_condition (hb : D.Built) (hi : i ∈ gates D T) (hj : j ∈ gates D T) :
    T ∉ loops (D.run a) ∧ T ∈ loops (D.run (turn i (turn j a))) ↔
      ∃ t, forkAt D (D.run a) T i j t := by
  constructor
  · rintro ⟨hn,ht⟩
    obtain ⟨P,Q,R,h,u,v,w⟩ := fork_exists D hb hi hj hn ht
    exact ⟨(P,Q,R),⟨h,u⟩,v,w⟩
  rintro ⟨t,⟨h,rfl⟩,u,v⟩
  exact ⟨h.small,h.gather D u v⟩

theorem fork_sum (hb : D.Built) (hi : i ∈ gates D T) (hj : j ∈ gates D T)
    (a : Toss ι) (F : Finset α → Finset α → Finset α → ℝ) (r : ℝ)
    (he : ∀ P Q R, Three (D.run a) P Q R → T = P ∪ Q ∪ R →
      Meets D i P Q → Meets D j P R → F P Q R = r) :
    triSum (D.run a) T (fun P Q R =>
      if Meets D i P Q ∧ Meets D j P R then F P Q R else 0) =
    if T ∉ loops (D.run a) ∧ T ∈ loops (D.run (turn i (turn j a))) then r else 0 := by
  simp only [triSum,← ite_and]
  by_cases h : T ∉ loops (D.run a) ∧ T ∈ loops (D.run (turn i (turn j a)))
  · obtain ⟨t,ht⟩ := (fork_condition D hb hi hj).mp h
    rw [ite_eq_left h,sum_eq_single_of_mem t (mem_univ _)]
    · unfold forkAt at ht
      rw [ite_eq_left ht]
      exact he _ _ _ ht.1.1 ht.1.2 ht.2.1 ht.2.2
    intro u _ hn
    exact ite_eq_right fun hu => hn (fork_unique D hu ht)
  rw [ite_eq_right h]
  exact sum_eq_zero fun t _ => ite_eq_right fun he => h ((fork_condition D hb hi hj).mpr ⟨t,he⟩)

end Mott.Wind.Probe
