module

public import Winding.Harmonic

/-! # Local and global energy of the marked circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {B : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def entering (B : Finset α) (e : α) (q : α → ℝ) (z : α) :=
  field D B e q z + q z

def bill (B : Finset α) (e : α) (q : α → ℝ) (i : ι) :=
  if D.left i ∈ B ∧ D.right i ∈ B then
    (entering D B e q (D.left i) - entering D B e q (D.right i)) ^ 2 / 2 else 0

def energy (B : Finset α) (e : α) (q : α → ℝ) := ∑ i, bill D B e q i

theorem bill_nonneg (B : Finset α) (e : α) (q : α → ℝ) (i : ι) :
    0 ≤ bill D B e q i := by
  unfold bill
  split <;> positivity

theorem energy_nonneg (B : Finset α) (e : α) (q : α → ℝ) :
    0 ≤ energy D B e q := sum_nonneg fun i _ => bill_nonneg _ _ _ _ i

theorem switch_gap (hl : D.left i ∈ B) (hr : D.right i ∈ B) (e : α) (q : α → ℝ) :
    (entering D B e q (D.left i) - entering D B e q (D.right i)) ^ 2 =
      2 * bill D B e q i := by
  rw [bill,ite_eq_left (And.intro hl hr)]
  ring

theorem idle_gate (hb : D.Built) (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) (hz : z ∈ B)
    (hu : z = D.left i ∨ z = D.right i) (hn : ¬ (D.left i ∈ B ∧ D.right i ∈ B)) :
    field D B e q (D.run c z) = entering D B e q z := by
  refine single_law D hb hc hq hz fun j hj => ?_
  rcases hu with rfl|rfl <;> rcases hj with h|h
  · rwa [← hb.first h]
  · exact (hb.separate _ _ h).elim
  · exact (hb.separate _ _ h.symm).elim
  rwa [← hb.second h]

theorem gate_change (hb : D.Built) (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) (hz : z ∈ B) (hu : z = D.left i ∨ z = D.right i) :
    (entering D B e q z - field D B e q (D.run c z)) ^ 2 ≤ bill D B e q i := by
  by_cases h : D.left i ∈ B ∧ D.right i ∈ B
  · obtain ⟨hl,hr⟩ := switch_law D hb hc h.1 h.2 hq
    have := switch_gap D h.1 h.2 e q
    unfold entering at *
    rcases hu with rfl|rfl <;> (first | rw [hl] | rw [hr]) <;>
      linarith only [this,bill_nonneg D B e q i]
  rw [idle_gate D hb hc hq hz hu h,sub_self,zero_pow (by decide)]
  exact bill_nonneg D B e q i

def dropAt (B : Finset α) (e : α) (q : α → ℝ) (c : Toss ι) (z : α) :=
  if z ∈ B then entering D B e q z ^ 2 - field D B e q (D.run c z) ^ 2 else 0

theorem gate_drop (hb : D.Built) (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) (i : ι) :
    dropAt D B e q c (D.left i) + dropAt D B e q c (D.right i) = bill D B e q i := by
  by_cases h : D.left i ∈ B ∧ D.right i ∈ B
  · obtain ⟨hl,hr⟩ := switch_law D hb hc h.1 h.2 hq
    rw [dropAt,dropAt,ite_eq_left h.1,ite_eq_left h.2,hl,hr,bill,ite_eq_left h]
    unfold entering
    ring
  have hu (z : α) (hz : z = D.left i ∨ z = D.right i) : dropAt D B e q c z = 0 := by
    unfold dropAt
    split
    next hv => rw [idle_gate D hb hc hq hv hz h,sub_self]
    rfl
  rw [hu _ (.inl rfl),hu _ (.inr rfl),bill,ite_eq_right h,zero_add]

theorem sum_inputs (hb : D.Built) (t : α → ℝ)
    (ht : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) → t z = 0) :
    ∑ i, (t (D.left i) + t (D.right i)) = ∑ z, t z := by
  have hd : Disjoint (univ.image D.left) (univ.image D.right) := by
    rw [disjoint_left]
    rintro _ hz hz'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    obtain ⟨v,_,he⟩ := mem_image.mp hz'
    exact hb.separate u v he.symm
  rw [sum_add_distrib,← sum_image hb.first.injOn,← sum_image hb.second.injOn,← sum_union hd]
  refine sum_subset (subset_univ _) fun z _ hn => ht z ?_ ?_
  · exact fun i h => hn (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,h.symm⟩))
  exact fun i h => hn (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,h.symm⟩))

theorem energy_formula (hb : D.Built) (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) :
    energy D B e q =
      ∑ z ∈ B, (2 * q z * field D B e q z + q z ^ 2) := by
  have hi : B ∈ loops (D.run c) := hc ▸ listed _ _
  have ht : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) → dropAt D B e q c z = 0 := by
    intro z hl hr
    unfold dropAt
    split
    next hz =>
      rw [unbranched D hc hq hz (fun a _ => hb.other z hl hr a c),entering,sub_self]
    rfl
  rw [energy,sum_congr rfl (fun i _ => (gate_drop D hb hc hq i).symm),sum_inputs D hb _ ht]
  unfold dropAt
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
    loop_sum hi (fun z => field D B e q z ^ 2),← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by unfold entering; ring

end Mott.Wind
