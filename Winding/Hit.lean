module

public import Mott.CycleCount
public import Mott.CycleVector

/-! # Counting only cycles hit by a prescribed set of real labels

A bounded test of split and merge. The error from cutting a cycle
inside a single arc will be kept as a Gram kernel. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind

variable {p : ℕ} {f g : Wiring p} {i j x y a b : Fin p} {E : Finset (Fin p)}

def ticket (E : Finset (Fin p)) (f : Wiring p) (x : Fin p) : ℝ :=
  flag (Live f E x) / (orbit f x).card

def hitCount (E : Finset (Fin p)) (f : Wiring p) := ∑ x, ticket E f x

theorem live_iff_mem : Live f E i ↔ ∃ e ∈ E, e ∈ orbit f i := by
  simp only [Live,mem_orbit]
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨Perm.SameCycle.symm,Perm.SameCycle.symm⟩

theorem live_same (h : f.SameCycle i j) : Live f E i ↔ Live f E j := by
  rw [live_iff_mem,live_iff_mem,orbit_eq h]

theorem ticket_sum (E : Finset (Fin p)) (f : Wiring p) (i : Fin p) :
    ∑ x ∈ orbit f i, ticket E f x = flag (Live f E i) := by
  have he (x) (hx : x ∈ orbit f i) : ticket E f x = ticket E f i := by
    rw [ticket,ticket,← live_same (mem_orbit.mp hx),orbit_const hx]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,ticket,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr (orbit_positive _ _)).ne']

theorem tickets (E : Finset (Fin p)) (f : Wiring p) : |hitCount E f| ≤ E.card := by
  have ht (x) : 0 ≤ ticket E f x := div_nonneg (flag_nonneg _) (Nat.cast_nonneg _)
  rw [hitCount,abs_of_nonneg (sum_nonneg fun x _ => ht x)]
  calc
    _ ≤ ∑ x, ∑ e ∈ E, if x ∈ orbit f e then ticket E f x else 0 := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : Live f E x
      · obtain ⟨e,he,hs⟩ := h
        refine le_trans ?_ (single_le_sum (f := fun e =>
          if x ∈ orbit f e then ticket E f x else 0)
          (fun _ _ => ite_nonneg (ht _) le_rfl) he)
        rw [ite_eq_left (mem_orbit.mpr hs)]
      rw [ticket,flag_zero h,zero_div]
      simp
    _ = _ := by
      rw [sum_comm]
      have he (e) (he : e ∈ E) :
          ∑ x, (if x ∈ orbit f e then ticket E f x else 0) = 1 := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,ticket_sum,
          flag_one (show Live f E e from ⟨_,he,.rfl⟩)]
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]

theorem hit_join (h : FlipAt f g i j) (hn : ¬ f.SameCycle i j) (E : Finset (Fin p)) :
    hitCount E g - hitCount E f = -(flag (Live f E i) * flag (Live f E j)) := by
  have ha (a) (hh : a ∈ (orbit g i)ᶜ) : ticket E g a = ticket E f a := by
    rw [h.orbits_join hn,mem_compl] at hh
    simp only [ticket,live_iff_mem,h.outside hh]
  unfold hitCount
  rw [← sum_add_sum_compl (orbit g i) (ticket E g),
    ← sum_add_sum_compl (orbit g i) (ticket E f),sum_congr rfl ha,
    add_sub_add_right_eq_sub,ticket_sum,h.orbits_join hn,
    sum_union (orbit_apart hn),ticket_sum,ticket_sum]
  have hu : Live g E i ↔ Live f E i ∨ Live f E j := by
    simp only [live_iff_mem,h.orbits_join hn,mem_union,and_or_left,exists_or]
  rw [hu]
  by_cases hi : Live f E i <;> by_cases hj : Live f E j <;> norm_num [flag,hi,hj]

theorem hit_delta (h : FlipAt f g i j) (hn : i ≠ j) (E : Finset (Fin p)) :
    |hitCount E g - hitCount E f| ≤ 1 := by
  have hu (σ : Wiring p) :
      |-(flag (Live σ E i) * flag (Live σ E j))| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg (mul_nonneg (flag_nonneg _) (flag_nonneg _))]
    exact (mul_le_of_le_one_right (flag_nonneg _) (flag_unit _).2).trans (flag_unit _).2
  rcases h.cases hn with ⟨hn,_⟩ | ⟨_,hn⟩
  · rw [hit_join h hn]; exact hu _
  rw [abs_sub_comm,hit_join h.symm hn]; exact hu _

end Mott.Wind
