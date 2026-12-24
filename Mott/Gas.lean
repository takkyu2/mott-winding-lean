module

public import Mott.Animals
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

/-! # A finite gas of connected objects
A configuration is an unordered set. Each object excludes its entire closed neighborhood. -/

@[expose] public section
noncomputable section
open Classical Finset

namespace Mott

structure Catalogue (V Ω : Type) where
  graph : Vicinity V
  supp : Ω → Finset V

namespace Catalogue
variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {D E : Finset V} {A : Finset Ω} {p q : Ω} {x : V}

def ban (p : Ω) := F.graph.near (F.supp p)

def objects (D : Finset V) : Finset Ω :=
  univ.filter fun p => F.supp p ⊆ D ∧ F.graph.Connected (F.supp p)

def bags (D : Finset V) : Finset (Finset Ω) :=
  (F.objects D).powerset.filter fun A =>
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (F.ban p) (F.supp q)

omit [DecidableEq Ω] in
@[simp] theorem mem_objects :
    p ∈ F.objects D ↔ F.supp p ⊆ D ∧ F.graph.Connected (F.supp p) := by
  simp [objects]

@[simp] theorem mem_bags : A ∈ F.bags D ↔ A ⊆ F.objects D ∧
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (F.ban p) (F.supp q) := by
  simp [bags]

theorem empty_mem (D : Finset V) : ∅ ∈ F.bags D := by simp

omit [DecidableEq Ω] in
theorem objects_mono (h : D ⊆ E) : F.objects D ⊆ F.objects E := by
  intro p hp
  obtain ⟨hp,hc⟩ := F.mem_objects.mp hp
  exact F.mem_objects.mpr ⟨hp.trans h,hc⟩

theorem bags_mono (h : D ⊆ E) : F.bags D ⊆ F.bags E := fun _ ha =>
  F.mem_bags.mpr ⟨(F.mem_bags.mp ha).1.trans (F.objects_mono h), (F.mem_bags.mp ha).2⟩

theorem bags_subset {B : Finset Ω} (ha : A ∈ F.bags D) (hs : B ⊆ A) : B ∈ F.bags D := by
  obtain ⟨ho,he⟩ := F.mem_bags.mp ha
  exact F.mem_bags.mpr ⟨hs.trans ho, fun p hp q hq => he _ (hs hp) _ (hs hq)⟩

theorem bags_sdiff : A ∈ F.bags (D \ E) ↔ A ∈ F.bags D ∧
    ∀ q ∈ A, Disjoint E (F.supp q) := by
  constructor
  · intro ha
    refine ⟨F.bags_mono sdiff_subset ha,fun q hq => disjoint_left.mpr fun x hx he => ?_⟩
    exact (mem_sdiff.mp ((F.mem_objects.mp ((F.mem_bags.mp ha).1 hq)).1 he)).2 hx
  · rintro ⟨ha,hd⟩
    obtain ⟨ho,hp⟩ := F.mem_bags.mp ha
    refine F.mem_bags.mpr ⟨fun q hq => ?_,hp⟩
    obtain ⟨hs,hc⟩ := F.mem_objects.mp (ho hq)
    exact F.mem_objects.mpr ⟨fun x hx => mem_sdiff.mpr
      ⟨hs hx,fun he => disjoint_left.mp (hd q hq) he hx⟩,hc⟩

omit [DecidableEq Ω] [Fintype Ω] in
theorem ban_symm (h : Disjoint (F.ban p) (F.supp q)) : Disjoint (F.ban q) (F.supp p) := by
  apply disjoint_left.mpr
  intro x hx hp
  obtain ⟨y,hy,e⟩ := F.graph.mem_near.mp hx
  exact disjoint_left.mp h (F.graph.mem_near.mpr ⟨x,hp,F.graph.flip e⟩) hy

theorem fresh (hp : p ∈ F.objects D) (ha : A ∈ F.bags (D \ F.ban p)) : p ∉ A := by
  intro h
  obtain ⟨x,hx⟩ := (F.mem_objects.mp hp).2.1
  exact disjoint_left.mp ((F.bags_sdiff.mp ha).2 p h) (F.graph.subset_near _ hx) hx

theorem bags_insert (hp : p ∈ F.objects D) (ha : A ∈ F.bags (D \ F.ban p)) :
    insert p A ∈ F.bags D := by
  obtain ⟨ha,hd⟩ := F.bags_sdiff.mp ha
  obtain ⟨hs,hc⟩ := F.mem_bags.mp ha
  refine F.mem_bags.mpr ⟨insert_subset hp hs, ?_⟩
  intro a hae b hbe e
  rcases mem_insert.mp hae with rfl|hua <;> rcases mem_insert.mp hbe with rfl|hub
  · exact (e rfl).elim
  · exact hd _ hub
  · exact F.ban_symm (hd _ hua)
  · exact hc _ hua _ hub e

theorem bags_erase (ha : A ∈ F.bags D) (hp : p ∈ A) :
    A.erase p ∈ F.bags (D \ F.ban p) :=
  F.bags_sdiff.mpr ⟨F.bags_subset ha (erase_subset _ _), fun _ hq =>
    (F.mem_bags.mp ha).2 _ hp _ (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm⟩

theorem pointed (D : Finset V) (f : Ω → Finset Ω → ℝ) :
    ∑ A ∈ F.bags D, ∑ p ∈ A, f p A =
      ∑ p ∈ F.objects D, ∑ B ∈ F.bags (D \ F.ban p), f p (insert p B) := by
  calc
    _ = ∑ A ∈ F.bags D, ∑ p ∈ F.objects D, if p ∈ A then f p A else 0 := by
      refine sum_congr rfl fun A hA => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (F.mem_bags.mp hA).1]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_filter]
      refine sum_bij' (fun A _ => A.erase p) (fun B _ => insert p B)
        (fun A hA => F.bags_erase (mem_filter.mp hA).1 (mem_filter.mp hA).2)
        (fun B hB => mem_filter.mpr ⟨F.bags_insert hp hB,mem_insert_self _ _⟩)
        (fun A hA => insert_erase (mem_filter.mp hA).2)
        (fun B hB => erase_insert (F.fresh hp hB)) ?_
      intro A hA; rw [insert_erase (mem_filter.mp hA).2]

def partition (w : Ω → ℝ) (D : Finset V) := ∑ A ∈ F.bags D, ∏ p ∈ A, w p

def massOn (w : Ω → ℝ) (D : Finset V) (f : Finset Ω → ℝ) :=
  ∑ A ∈ F.bags D, (∏ p ∈ A, w p) * f A

theorem partition_one_le {w : Ω → ℝ} (hw : ∀ p, 0 ≤ w p) (D : Finset V) :
    1 ≤ F.partition w D := by
  unfold partition
  simpa only [prod_empty] using single_le_sum (f := fun A => ∏ p ∈ A, w p)
    (fun A _ => prod_nonneg fun p _ => hw p) (F.empty_mem D)

theorem partition_mono {w : Ω → ℝ} (hw : ∀ p, 0 ≤ w p) (h : D ⊆ E) :
    F.partition w D ≤ F.partition w E :=
  sum_le_sum_of_subset_of_nonneg (F.bags_mono h) fun _ _ _ =>
    prod_nonneg fun p _ => hw p

theorem campbell (w : Ω → ℝ) (D : Finset V) (f : Ω → Finset Ω → ℝ) :
    F.massOn w D (fun A => ∑ p ∈ A, f p A) =
    ∑ p ∈ F.objects D, w p *
      F.massOn w (D \ F.ban p) (fun B => f p (insert p B)) := by
  unfold massOn
  simp only [mul_sum]
  rw [F.pointed D (fun p A => (∏ q ∈ A, w q) * f p A)]
  refine sum_congr rfl fun p hp => sum_congr rfl fun A ha => ?_
  rw [prod_insert (F.fresh hp ha), mul_assoc]

end Catalogue
end Mott
