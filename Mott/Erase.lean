module

public import Mott.Gas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exact one-vertex deletion and a lower bound for available space -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott.Catalogue

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w f : Ω → ℝ} {D E : Finset V} {A : Finset Ω} {p q : Ω} {x : V}

theorem massOn_const (w : Ω → ℝ) (D : Finset V) (a : ℝ) :
    F.massOn w D (fun _ => a) = F.partition w D * a := by
  rw [partition,sum_mul]; rfl

theorem massOn_add (w : Ω → ℝ) (D : Finset V) (f g : Finset Ω → ℝ) :
    F.massOn w D (fun A => f A + g A) = F.massOn w D f + F.massOn w D g := by
  simp only [massOn,mul_add,sum_add_distrib]

theorem massOn_sub (w : Ω → ℝ) (D : Finset V) (f g : Finset Ω → ℝ) :
    F.massOn w D (fun A => f A - g A) = F.massOn w D f - F.massOn w D g := by
  simp only [massOn,mul_sub,sum_sub_distrib]

theorem massOn_mul (w : Ω → ℝ) (D : Finset V) (a : ℝ) (g : Finset Ω → ℝ) :
    F.massOn w D (fun A => a * g A) = a * F.massOn w D g := by
  simp only [massOn,mul_sum,mul_left_comm a]

theorem massOn_congr {g k : Finset Ω → ℝ} (h : ∀ A ∈ F.bags D, g A = k A) :
    F.massOn w D g = F.massOn w D k :=
  sum_congr rfl fun A ha => congrArg (_ * ·) (h A ha)

theorem massOn_le {g k : Finset Ω → ℝ} (hw : ∀ p, 0 ≤ w p) (h : ∀ A ∈ F.bags D, g A ≤ k A) :
    F.massOn w D g ≤ F.massOn w D k :=
  sum_le_sum fun A ha => mul_le_mul_of_nonneg_left (h A ha) (prod_nonneg fun p _ => hw p)

theorem partition_pos (hw : ∀ p, 0 ≤ w p) (D : Finset V) : 0 < F.partition w D :=
  zero_lt_one.trans_le (F.partition_one_le hw D)

def hits (D : Finset V) (x : V) := (F.objects D).filter fun p => x ∈ F.supp p

omit [DecidableEq Ω] in
theorem mem_hits : p ∈ F.hits D x ↔ p ∈ F.objects D ∧ x ∈ F.supp p := mem_filter

theorem erase_bags (D : Finset V) (x : V) :
    F.bags (D.erase x) = (F.bags D).filter fun A => ∀ p ∈ A, x ∉ F.supp p := by
  have he : D.erase x = D \ {x} := by ext; simp [and_comm]
  ext A
  rw [he,F.bags_sdiff,mem_filter]
  simp only [disjoint_singleton_left]

theorem at_most_one (ha : A ∈ F.bags D) (hp : p ∈ A) (hq : q ∈ A)
    (hx : x ∈ F.supp p) (hy : x ∈ F.supp q) : p = q := by
  by_contra hn
  exact disjoint_left.mp ((F.mem_bags.mp ha).2 _ hp _ hq hn) (F.graph.subset_near _ hx) hy

theorem deletion (w : Ω → ℝ) (D : Finset V) (x : V) (g : Finset Ω → ℝ) :
    F.massOn w D g = F.massOn w (D.erase x) g +
      ∑ p ∈ F.hits D x, w p * F.massOn w (D \ F.ban p) (fun A => g (insert p A)) := by
  have hp := F.campbell w D (fun p A => if x ∈ F.supp p then g A else 0)
  have hh : F.massOn w D (fun A => ∑ p ∈ A, if x ∈ F.supp p then g A else 0) =
      ∑ p ∈ F.hits D x, w p * F.massOn w (D \ F.ban p) (fun A => g (insert p A)) := by
    rw [hp,hits,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases he : x ∈ F.supp p <;> simp [he,massOn]
  rw [← hh,massOn, massOn, F.erase_bags, sum_filter, massOn, ← sum_add_distrib]
  refine sum_congr rfl fun A ha => ?_
  by_cases he : ∀ p ∈ A, x ∉ F.supp p
  · rw [ite_eq_left he, sum_eq_zero (fun p h => ite_eq_right (he p h)),mul_zero, add_zero]
  rw [ite_eq_right he,zero_add]
  push Not at he
  obtain ⟨p,hp,hx⟩ := he
  rw [sum_eq_single_of_mem p hp (fun q hq hn => ite_eq_right
    (fun hh => hn (F.at_most_one ha hq hp hh hx))), ite_eq_left hx]

theorem deletionZ (w : Ω → ℝ) (D : Finset V) (x : V) :
    F.partition w D = F.partition w (D.erase x) +
      ∑ p ∈ F.hits D x, w p * F.partition w (D \ F.ban p) := by
  simpa only [massOn_const,mul_one] using F.deletion w D x (fun _ => 1)

omit [DecidableEq Ω] in
theorem ban_erase (hp : p ∈ F.hits D x) : D \ F.ban p ⊆ D.erase x := by
  intro y hy
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hy
  exact mem_erase.mpr ⟨fun e => hn (e.symm ▸ F.graph.subset_near _ (F.mem_hits.mp hp).2),hd⟩

theorem deletion_le (hw : ∀ p, 0 ≤ w p)
    (hs : ∀ D x, ∑ p ∈ F.hits D x, w p ≤ 1) (D : Finset V) (x : V) :
    F.partition w D ≤ 2 * F.partition w (D.erase x) := by
  rw [F.deletionZ w D x, two_mul]
  apply add_le_add_right
  calc
    _ ≤ ∑ p ∈ F.hits D x, w p * F.partition w (D.erase x) :=
      sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (F.partition_mono hw (F.ban_erase hp)) (hw p)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (F.partition_pos hw _).le (hs _ _)

theorem avoid (hw : ∀ p, 0 ≤ w p)
    (hs : ∀ D x, ∑ p ∈ F.hits D x, w p ≤ 1) (D E : Finset V) :
    F.partition w D ≤ 2 ^ E.card * F.partition w (D \ E) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert x E hx ih =>
    have he : D \ insert x E = (D \ E).erase x := by ext; simp; tauto
    rw [he,card_insert_of_notMem hx,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (F.deletion_le hw hs _ _) (by positivity))

omit [DecidableEq Ω] in
theorem objects_sum {g : Ω → ℝ} (hg : ∀ p, 0 ≤ g p) {c : ℝ}
    (hc : ∀ x, ∑ p ∈ F.hits D x, g p ≤ c) :
    ∑ p ∈ F.objects D, g p ≤ D.card * c := by
  calc
    _ ≤ ∑ p ∈ F.objects D, ∑ x ∈ D, if x ∈ F.supp p then g p else 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hs,⟨x,hx⟩,_⟩ := F.mem_objects.mp hp
      have h := single_le_sum (f := fun x => if x ∈ F.supp p then g p else 0)
        (fun _ _ => by split; exact hg p; exact le_rfl) (hs hx)
      rwa [ite_eq_left hx] at h
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [hits,sum_filter,sum_const,nsmul_eq_mul] using sum_le_sum (s := D) fun x _ => hc x

end Mott.Catalogue
