module

public import Mott.Factor

/-! # The part attached to four marked boundary cells -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace Mott
namespace Vicinity

variable {V : Type} [DecidableEq V] (G : Vicinity V) {D R : Finset V} {x : V}

/-- Union of the components touching R. Only active seeds are included. -/
def reach (D R : Finset V) := D.filter fun y =>
  ∀ A : Finset V, G.Sealed D A → (∀ i ∈ D, i ∈ R → i ∈ A) → y ∈ A

omit [DecidableEq V] in
theorem reach_subset (D R : Finset V) : G.reach D R ⊆ D := filter_subset _ _

omit [DecidableEq V] in
theorem reach_seed (hd : x ∈ D) (hr : x ∈ R) : x ∈ G.reach D R :=
  mem_filter.mpr ⟨hd,fun _ _ h => h _ hd hr⟩

omit [DecidableEq V] in
theorem reach_sealed (D R : Finset V) : G.Sealed D (G.reach D R) := by
  intro y hy z hz e
  exact mem_filter.mpr ⟨hz,fun A h hr => h _ ((mem_filter.mp hy).2 A h hr) _ hz e⟩

theorem reach_rooted (D R : Finset V) : G.Rooted (G.reach D R) R := by
  intro B hb hr y hy
  have h := G.reach_sealed D R
  have hs : G.Sealed D (B ∩ G.reach D R) := by
    intro a ha b hh e
    have hc := h _ (mem_inter.mp ha).2 _ hh e
    exact mem_inter.mpr ⟨hb _ (mem_inter.mp ha).1 _ hc e,hc⟩
  exact (mem_inter.mp ((mem_filter.mp hy).2 _ hs fun i hi hi' => mem_inter.mpr
    ⟨hr i (G.reach_seed hi hi') hi',G.reach_seed hi hi'⟩)).1

end Vicinity

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {h t : ℝ} {z : Film S K n m} {G : Vicinity S}
  {A : Finset (Cell S m)} {a b x : S}

def rim (m : ℕ) (a b : S) : Finset (Cell S m) :=
  {(0,a),(0,b),(Fin.last m,a),(Fin.last m,b)}

omit [Fintype S] in
theorem rim_card (m : ℕ) (a b : S) : (rim m a b).card ≤ 4 := by
  unfold rim
  have h1 := card_insert_le (0,a) ({(0,b),(Fin.last m,a),(Fin.last m,b)} : Finset (Cell S m))
  have h2 := card_insert_le (0,b) ({(Fin.last m,a),(Fin.last m,b)} : Finset (Cell S m))
  have h3 := card_insert_le (Fin.last m,a) ({(Fin.last m,b)} : Finset (Cell S m))
  rw [card_singleton] at h3
  omega

def Joined (z : Film S K n m) (a b : S) : Prop :=
  ∀ x, initial z x + (if a = x then 1 else 0) = finalCount z x + (if b = x then 1 else 0)

def Holds (A : Finset (Cell S m)) (z : Film S K n m) (a b : S) : Prop :=
  ∀ c ∈ support z, c ∈ rim m a b → c ∈ A

omit [Fintype S] [NeZero K] in
theorem splice_initial (A : Finset (Cell S m)) (z u : Film S K n m) (x : S) :
    initial (splice A z u) x = if (0,x) ∈ A then initial z x else initial u x :=
  splice_input _ _ _ _ _ _

omit [NeZero K] in
theorem splice_final {u : Film S K n m} (hz : Isolated A z) (hu : Isolated A u) (x : S) :
    finalCount (splice A z u) x =
      if (Fin.last m,x) ∈ A then finalCount z x else finalCount u x :=
  splice_arrive hz hu _ _ _

theorem holds_endpoints (hi : Isolated A z) (hh : Holds A z a b) (hx : x = a ∨ x = b) :
    initial (splice A z blank) x = initial z x ∧
    finalCount (splice A z blank) x = finalCount z x ∧
    initial (splice A blank z) x = 1 ∧ finalCount (splice A blank z) x = 1 := by
  have h0 : (0,x) ∈ support z → (0,x) ∈ A := fun he => hh _ he (by
    rcases hx with rfl|rfl <;> simp [rim])
  have ht : (Fin.last m,x) ∈ support z → (Fin.last m,x) ∈ A := fun he => hh _ he (by
    rcases hx with rfl|rfl <;> simp [rim])
  have hb : finalCount (blank (K := K) (n := n) (m := m)) x = 1 := blank_arrive _ _ _
  have hb' : initial (blank (K := K) (n := n) (m := m)) x = 1 := rfl
  rw [splice_initial,splice_final hi (blank_isolated _),splice_initial,
    splice_final (blank_isolated _) hi,hb,hb']
  have hi0 (he : (0,x) ∉ A) : initial z x = 1 := (vacant_unit (mt h0 he)).1
  have hit (he : (Fin.last m,x) ∉ A) : finalCount z x = 1 := (vacant_unit (mt ht he)).2
  split_ifs <;> simp_all

theorem open_split (rz : Routed G z) (hs : (G.cylinder m).Sealed (support z) A)
    (hv : Valid z) (hj : Joined z a b) (hh : Holds A z a b) :
    Joined (restrictTo A z) a b ∧ Closed (restrictTo Aᶜ z) := by
  have hi := isolated_of_sealed rz (Subset.refl _) hs
  have he (x) (hx : ¬(x = a ∨ x = b)) : endTape (z (Fin.last m)) x = beginTape (z 0) x := by
    have h := hj x
    rw [ite_eq_right (fun e => hx (.inl e.symm)),ite_eq_right (fun e => hx (.inr e.symm)),
      Nat.add_zero,Nat.add_zero] at h
    exact h.symm
  unfold restrictTo
  rw [← complement_splice A z blank]
  refine ⟨?_,splice_valid (by simp) (Subset.refl _) (blank_routed G) rz hs blank_closed.1 hv,
    funext fun x => ?_⟩
  · intro x
    by_cases hx : x = a ∨ x = b
    · obtain ⟨hl,hr,_⟩ := holds_endpoints hi hh hx
      rw [hl,hr]; exact hj x
    rw [ite_eq_right (fun e => hx (.inl e.symm)),ite_eq_right (fun e => hx (.inr e.symm)),
      Nat.add_zero,Nat.add_zero]
    exact (spliced_boundary (Subset.refl _) (by simp) rz (blank_routed _) hs
      (G.periodic x m) (he x hx) (congrFun blank_closed.2 x)).symm
  · by_cases hx : x = a ∨ x = b
    · obtain ⟨_,_,hl,hr⟩ := holds_endpoints hi hh hx
      rw [hl,hr]
    exact spliced_boundary (by simp) (Subset.refl _) (blank_routed _) rz hs
      (G.periodic x m) (congrFun blank_closed.2 x) (he x hx)


theorem open_factor (hsB : Supported G B) (hb : ∀ x, B x x = 0)
    (hs : (G.cylinder m).Sealed (support z) A) (hh : Holds A z a b)
    (hz : filmWeight B h t (openJoin a b) z ≠ 0) :
    filmWeight B h t (openJoin a b) (restrictTo A z) * closedW B h t (restrictTo Aᶜ z) =
      filmWeight B h t (openJoin a b) z := by
  have hv : Valid z := film_linked hz
  have hj : Joined z a b := by
    have hn := right_ne_zero_of_mul hz
    unfold openJoin at hn
    split at hn
    · assumption
    contradiction
  have rr := film_routed hsB hz
  have hi := isolated_of_sealed rr (Subset.refl _) hs
  have hl : Valid (restrictTo A z) := splice_valid (Subset.refl _) (by simp)
    rr (blank_routed _) hs hv blank_closed.1
  obtain ⟨hj',hu⟩ := open_split rr hs hv hj hh
  have he : finalCount (restrictTo A z) a = finalCount z a :=
    (holds_endpoints hi hh (.inl rfl)).2.1
  rw [filmWeight_valid hv,filmWeight_valid hl,closedW_eq hu]
  unfold Joined at hj hj'
  rw [openJoin,openJoin,ite_eq_left hj,ite_eq_left hj',he,mul_right_comm,
    localWeight_split hb]

end Mott
