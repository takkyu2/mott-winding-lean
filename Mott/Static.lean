module

public import Mott.Fugacity
public import Mott.Regular

/-! # Single-site static holes and doubles through every time layer -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}
  {B : Matrix S S ℝ} {h t w : ℝ} {z : Film S K n m} {G : Vicinity S}

variable [NeZero K]

def column (m : ℕ) (x : S) := univ.image (fun j : Fin (m+1) => (j,x))

def stationary (n m : ℕ) (k : Fin (K+1)) (x : S) : Film S K n m :=
  fun _ _ y => if y = x then ⟨k,fun _ => y⟩ else idle y

omit [Fintype S] in
@[simp] theorem mem_column {j : Fin (m+1)} {x y : S} : (j,y) ∈ column m x ↔ y = x := by
  simp [column,eq_comm]

omit [Fintype S] in
theorem column_card (m : ℕ) (x : S) : (column m x).card = m+1 := by
  rw [column,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),card_univ,Fintype.card_fin]

omit [Fintype S] in
theorem column_connected (G : Vicinity S) (m : ℕ) (x : S) :
    (G.cylinder m).Connected (column m x) := by
  refine ⟨⟨(0,x),mem_column.mpr rfl⟩,?_⟩
  rintro ⟨i,y⟩ hi A ha hx ⟨j,z⟩ hj
  obtain rfl := mem_column.mp hi
  obtain rfl := mem_column.mp hj
  have e (l : Fin (m+1)) : (l,z) ∈ A ↔ (0,z) ∈ A := by
    induction l using Fin.induction with
    | zero => rfl
    | succ l ih =>
      exact (sealed_iff_mem ha (mem_column.mpr rfl) (mem_column.mpr rfl)
        (G.consecutive z l)).symm.trans ih
  exact (e j).mpr ((e i).mp (hx _ hi (mem_singleton_self _)))

variable {k : Fin (K+1)} {x y : S} {j : Fin (m+1)} {i : Fin (n+1)}

omit [Fintype S] in
theorem stationary_input (k : Fin (K+1)) (x y : S) :
    input (stationary n m k x j i) y = if y = x then k.val else 1 := by
  by_cases e : y = x <;> simp [input,stationary,e,idle]

omit [Fintype S] in
theorem stationary_still (x y : S) (u : Fin (stationary n m k x j i y).1.val) :
    (stationary n m k x j i y).2 u = y := by
  generalize he : stationary n m k x j i y = r at *
  by_cases hy : y = x
  · simp only [stationary,hy,ite_true] at he
    subst r; exact hy.symm
  simp only [stationary,hy,ite_false] at he
  subst r; rfl

theorem stationary_inward (k : Fin (K+1)) (x y : S) :
    inward y (stationary n m k x j i) = 0 :=
  (inward_zero _ _).mpr fun b h => (send_zero _ _).mpr fun u =>
    (stationary_still x b u).trans_ne h

theorem stationary_arrive (k : Fin (K+1)) (x : S) :
    arrive (stationary n m k x j i) = input (stationary n m k x j i) := by
  funext y
  have he := balance y (stationary n m k x j i)
  rwa [stationary_inward,(outward_zero _ _).mpr (stationary_still x y),
    Nat.add_zero,Nat.add_zero] at he

theorem stationary_closed (k : Fin (K+1)) (x : S) :
    Closed (stationary n m k x) :=
  ⟨⟨fun _ => stationary_arrive k x,fun _ _ => stationary_arrive k x⟩,stationary_arrive k x⟩

theorem stationary_support (hk : k.val ≠ 1) (x : S) :
    support (stationary n m k x) = column m x := by
  ext ⟨j,y⟩
  rw [mem_support,mem_active,mem_column]
  constructor
  · intro h
    by_contra hn
    exact h (fun i => ⟨ite_eq_right hn,stationary_inward k x y⟩)
  · rintro rfl h
    have he := (h.unit 0).1
    rw [stationary_input,ite_eq_left rfl] at he
    exact hk he

omit [Fintype S] in
theorem stationary_inj (k : Fin (K+1)) (hk : k.val ≠ 1) :
    Function.Injective (stationary (S := S) n m k) := by
  intro x y he
  by_contra hn
  have e := congrArg (fun z => initial z x) he
  simp [initial,beginTape,stationary_input,hn,hk] at e

theorem stationary_excess (k : Fin (K+1)) (x : S) :
    excess (stationary n m k x) = k.val - (1:ℤ) := by
  have he (y : S) : (initial (stationary n m k x) y : ℤ) - 1 =
      if y = x then (k.val : ℤ) - 1 else 0 := by
    by_cases e : y = x <;> simp [initial,beginTape,stationary_input,e]
  have hu := sum_congr (s₁ := univ) rfl fun y _ => he y
  simpa [excess,sum_sub_distrib] using hu

theorem stationary_draw (hb : ∀ x, B x x = 0) (k : Fin (K+1)) (x : S) :
    drawWeight B h t (stationary n m k x j i) = Real.exp (-t * atom h k.val) := by
  rw [drawWeight,prod_eq_single x]
  · rw [stationary,ite_eq_left rfl]; simp [rowWeight,leg,hb]
  · intro y _ hy; rw [stationary,ite_eq_right hy]; simp [rowWeight,idle,leg,hb]
  · simp

theorem stationary_weight (hb : ∀ x, B x x = 0) (k : Fin (K+1)) (x : S) :
    closedW B h t (stationary n m k x) = Real.exp (-elapsed n m t * atom h k.val) := by
  rw [closedW_eq (stationary_closed _ _)]
  simp only [localWeight,stationary_draw hb,prod_const,card_univ,Fintype.card_fin,
    ← Real.exp_nat_mul]
  congr 1
  unfold elapsed; ring


def defects (n m : ℕ) (k : Fin (K+1)) : Finset (Film S K n m) :=
  univ.image (stationary n m k)

theorem defects_card (hk : k.val ≠ 1) :
    (defects (S := S) n m k).card = Fintype.card S := by
  rw [defects,card_image_of_injective _ (stationary_inj _ hk),card_univ]

theorem defect_charge {p : Film S K n m} (hp : p ∈ defects n m k) :
    excess p = k.val - (1:ℤ) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  exact stationary_excess k x

theorem defect_weight (hb : ∀ x, B x x = 0) {p : Film S K n m} (hp : p ∈ defects n m k) :
    closedW B h t p = Real.exp (-elapsed n m t * atom h k.val) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  exact stationary_weight hb _ _

theorem defects_sub (G : Vicinity S) (hk : k.val ≠ 1) :
    defects n m k ⊆ (catalog G K n m).objects univ := by
  intro p hp
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  refine Catalogue.mem_objects _ |>.mpr ⟨subset_univ _,?_⟩
  change (G.cylinder m).Connected (support (stationary n m k x))
  rw [stationary_support hk]; exact column_connected _ _ _

theorem defects_candidates (hd : ∀ c : Cell S m, ((G.cylinder m).hood c).card ≤ 9)
    (hb : ∀ x, B x x = 0) (hh : |h| ≤ 3/8) (ht : 0 ≤ t) (hk : k.val ≠ 1) :
    (catalog G K n m).Candidates (closedW B h t) univ (defects n m k)
      (9 * ((m+1:ℕ):ℝ)) := by
  refine ⟨defects_sub _ hk,?_,?_,?_,?_⟩
  · intro p hp q hq hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    change Disjoint (support _) (support _)
    rw [stationary_support hk,stationary_support hk]
    apply disjoint_left.mpr
    rintro ⟨j,z⟩ h1 h2
    exact hn (congrArg (stationary n m k) ((mem_column.mp h1).symm.trans (mem_column.mp h2)))
  · intro p hp
    rw [defect_weight hb hp,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold elapsed; positivity))
      (atom_nonneg hh _)
  · intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    change (((G.cylinder m).near (support (stationary n m k x))).card : ℝ) ≤ _
    rw [stationary_support hk,mul_comm]
    have he := (G.cylinder m).near_card hd (column m x)
    rw [column_card] at he
    exact_mod_cast he
  · push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]

end Mott
