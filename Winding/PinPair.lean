module

public import Winding.FreeSums

/-! # Evaluation of an oriented two-cycle test at a single switch -/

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

theorem pair_add (f : Perm α) (F G : Bifun α) :
    pairAll f (fun A B => F A B + G A B) = pairAll f F + pairAll f G :=
  by simp only [pairAll,sum_add_distrib]

theorem pair_sub (f : Perm α) (F G : Bifun α) :
    pairAll f (fun A B => F A B - G A B) = pairAll f F - pairAll f G :=
  by simp only [pairAll,sum_sub_distrib]

theorem pair_mul (f : Perm α) (r : ℝ) (F : Bifun α) :
    pairAll f (fun A B => r * F A B) = r * pairAll f F :=
  by simp only [pairAll,mul_sum]

theorem pair_sum_comm {κ : Type} (f : Perm α) (s : Finset κ) (F : κ → Bifun α) :
    pairAll f (fun A B => ∑ i ∈ s, F i A B) = ∑ i ∈ s, pairAll f (F i) := by
  unfold pairAll
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pin_loop (f : Perm α) (x : α) (ha : A ∈ loops f) :
    x ∈ A ↔ loop f x = A := ⟨identify ha,fun h => h ▸ own _ _⟩

theorem pin_pair (f : Perm α) (x y : α) (F : Bifun α) :
    pairAll f (fun A B => flag (x ∈ A) * flag (y ∈ B) * F A B) =
      if f.SameCycle x y then 0 else F (loop f x) (loop f y) := by
  rw [pairAll,sum_eq_single_of_mem (loop f x) (listed _ _)]
  swap
  · intro A ha hn
    exact sum_eq_zero fun B _ => by
      rw [flag_zero (fun h => hn (identify ha h).symm),zero_mul,zero_mul]
  simp only [flag_one (own f x),one_mul]
  split
  next h =>
    refine sum_eq_zero fun B hb => ?_
    rw [flag_zero (fun hy => (mem_erase.mp hb).1
      ((identify (mem_erase.mp hb).2 hy).symm.trans (loop_eq h).symm)),zero_mul]
  next h =>
    have hi : loop f y ∈ (loops f).erase (loop f x) :=
      mem_erase.mpr ⟨fun he => h (mem_loop.mp (by rw [← he]; exact own _ _)),listed _ _⟩
    rw [sum_eq_single_of_mem _ hi,flag_one (own _ _),one_mul]
    exact fun _ hb hn => by
      rw [flag_zero (fun hy => hn (identify (mem_erase.mp hb).2 hy).symm),zero_mul]

omit [Fintype ι] in
theorem skew_pair (f : Perm α) (i : ι) (F : Bifun α) :
    pairAll f (fun A B => skewAt D i A B * F A B) =
      if SplitAt D f i then
        F (loop f (D.left i)) (loop f (D.right i)) -
        F (loop f (D.right i)) (loop f (D.left i)) else 0 := by
  have hh (A B : Finset α) : skewAt D i A B * F A B =
      flag (D.left i ∈ A) * flag (D.right i ∈ B) * F A B -
      flag (D.right i ∈ A) * flag (D.left i ∈ B) * F A B := by
    unfold skewAt; ring
  simp_rw [hh]
  rw [pair_sub,pin_pair,pin_pair,SplitAt]
  by_cases he : f.SameCycle (D.left i) (D.right i)
  · rw [ite_eq_left he,ite_eq_left he.symm,ite_eq_right (not_not.mpr he),sub_self]
  rw [ite_eq_right he,ite_eq_right (fun h => he h.symm),ite_eq_left he]

end Mott.Wind.Probe
