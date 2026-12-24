module

public import Mott.Pins
public import Mott.Entropy

/-! # Joint exits for a permutation wired by binary switches
The very same setting of a switch is used on every visit. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]

variable {α : Type} [Finite α] {x y : Toss ι} {P E T : Finset α}


theorem Apart.eq_of_at {i : ι} (h : Apart {i} x y) (hi : x i = y i) : x = y := by
  funext k
  by_cases hk : k = i
  · exact hk ▸ hi
  exact h k (by simpa using hk)

omit [Finite α] in
theorem FlipAt.transfer_arc {f g : Perm α} {a b i z : α} (he : FlipAt f g a b)
    (hu : i ∉ users f P a b) (hz : Arc f P i z) : Arc g P i z := by
  refine hz.transfer fun w hw => (he.other w ?_ ?_).symm
  · rintro rfl; exact hu (mem_users.mpr (.inl hw))
  · rintro rfl; exact hu (mem_users.mpr (.inr hw))

omit [Finite α] in
theorem FlipAt.read_iff {f g : Perm α} {a b i : α} (he : FlipAt f g a b)
    (hu : i ∉ users f P a b) (u v : α) :
    i ∈ users f P u v ↔ i ∈ users g P u v := by
  have hu' : i ∉ users g P a b := he.users_eq P ▸ hu
  rw [mem_users,mem_users]
  exact ⟨Or.imp (he.transfer_arc hu) (he.transfer_arc hu),
    Or.imp (he.symm.transfer_arc hu') (he.symm.transfer_arc hu')⟩

structure Switches (ι α : Type) [DecidableEq ι] where
  run : Toss ι → Perm α
  left : ι → α
  right : ι → α
  toggle : ∀ i x y, Apart {i} x y → x i ≠ y i → FlipAt (run x) (run y) (left i) (right i)

namespace Switches
variable (D : Switches ι α)

def reading (P : Finset α) (B : α → α → Prop) : Reading ι α where
  pins := P
  accept j x := B j (nextPin (D.run x) P j)
  read i x := users (D.run x) P (D.left i) (D.right i)
  inside _ _ := filter_subset _ _
  cap _ _ := users_card _ _ _ _
  stable i x y he := by
    by_cases hi : x i = y i
    · rw [he.eq_of_at hi]
    exact (D.toggle i x y he hi).users_eq _
  unused i x y he j _ hu := by
    by_cases hi : x i = y i
    · rw [he.eq_of_at hi]; simp
    have ht := D.toggle i x y he hi
    exact ⟨by rw [ht.next_fixed hu],fun k => ht.read_iff hu _ _⟩
  single i x y he hu := by
    by_cases hi : x i = y i
    · rw [he.eq_of_at hi]
    rw [(D.toggle i x y he hi).next_eq hu]

variable [Fintype ι] (C : Coins ι)

/-- Fourth-power simultaneous exit inequality; every pin may prescribe its own exit set. -/
theorem joint (P : Finset α) (B : α → α → Prop) :
    C.law.event (fun x => ∀ j ∈ P, B j (nextPin (D.run x) P j)) ^ 4 ≤
      ∏ j ∈ P, C.law.event (fun x => B j (nextPin (D.run x) P j)) :=
  (D.reading P B).fourth C

/-- Subset version of the simultaneous exit inequality; all pins in `P` are counted, including unconstrained ones. -/
theorem joint_sub (ht : T ⊆ P) (B : α → α → Prop) :
    C.law.event (fun x => ∀ j ∈ T, B j (nextPin (D.run x) P j)) ^ 4 ≤
      ∏ j ∈ T, C.law.event (fun x => B j (nextPin (D.run x) P j)) := by
  have he := D.joint C P (fun j z => j ∈ T → B j z)
  have hs (x) : (∀ j ∈ P, j ∈ T → B j (nextPin (D.run x) P j)) ↔
      (∀ j ∈ T, B j (nextPin (D.run x) P j)) :=
    ⟨fun h j hj => h j (ht hj) hj,fun h j _ => h j⟩
  simp only [hs] at he
  refine he.trans_eq ((prod_subset ht ?_).symm.trans ?_)
  · intro j _ hj
    simp only [hj,false_implies,Weighted.event_flag,flag_one trivial,Weighted.eval_const,C.total,mul_one]
  exact prod_congr rfl fun j hj => by simp [hj]

theorem avoid_prod [DecidableEq α] (hd : Disjoint T E) :
    C.law.event (fun x => ∀ j ∈ T, ¬Live (D.run x) E j) ^ 4 ≤
      ∏ j ∈ T, C.law.event (fun x => nextPin (D.run x) (T ∪ E) j ∈ T) := by
  simp only [avoids_iff hd]
  exact D.joint_sub C subset_union_left (fun _ z => z ∈ T)

end Switches

/- A scaled arithmetic-geometric mean bound, including empty products and zero factors. -/
omit [Finite α] in
theorem geom_scale {p : ℝ} {w : α → ℝ} (hp : 0 < p) (hn : ∀ j ∈ T, 0 ≤ w j)
    (hs : ∑ j ∈ T, w j ≤ T.card * p) : ∏ j ∈ T, w j ≤ p ^ T.card := by
  have he : ∑ j ∈ T, (w j / p - 1) ≤ 0 := by
    rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one,sub_nonpos,div_le_iff₀ hp]
    exact hs
  have hh : ∏ j ∈ T, w j / p ≤ 1 := by
    calc
      _ ≤ ∏ j ∈ T, Real.exp (w j / p - 1) := Finset.prod_le_prod₀
        (fun j hj => div_nonneg (hn _ hj) hp.le) fun j _ => by
          simpa using Real.add_one_le_exp (w j / p - 1)
      _ ≤ 1 := by rwa [← Real.exp_sum,Real.exp_le_one_iff]
  rwa [prod_div_distrib,prod_const,div_le_one (pow_pos hp _)] at hh

namespace Switches
variable [Fintype ι] (D : Switches ι α) (C : Coins ι)

/-- Pin-avoidance bound via AM–GM, averaging over the original wiring law before raising to the fourth power. -/
theorem avoid [DecidableEq α] (hd : Disjoint T E) {p : ℝ} (hp : 0 < p)
    (hs : ∑ j ∈ T, C.law.event (fun x => nextPin (D.run x) (T ∪ E) j ∈ T) ≤
      T.card * p ^ 4) :
    C.law.event (fun x => ∀ j ∈ T, ¬Live (D.run x) E j) ≤ p ^ T.card := by
  rw [← pow_le_pow_iff_left₀ (C.law.event_nonneg _) (pow_pos hp T.card).le
    (by decide : 4 ≠ 0),pow_right_comm p]
  exact (D.avoid_prod C hd).trans (geom_scale (pow_pos hp _) (fun _ _ => C.law.event_nonneg _) hs)

end Switches
end Mott
