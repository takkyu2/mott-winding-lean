module

public import Winding.ProbePairing

/-! # Isometry summed over all supports with arbitrary weights on the complementary cycles -/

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

variable (R : Finset α → ι → ℝ) (G : Finset α → Finset (Finset α) → ℝ)

variable (m : Bifun α)

theorem listed_single (f : Perm α) (T : Finset α) :
    (if T ∈ loops f then halfNorm D (R T) T else 0) = boxed T (oneShare D (R T)) f := by
  rcases eq_empty_or_nonempty T with rfl|⟨z,hz⟩
  · have hn : ∅ ∉ loops f := fun h => not_nonempty_empty (listed_nonempty h)
    simp [hn,boxed,oneShare,sealed_empty]
  rw [boxed_one D _ hz]
  by_cases ht : T ∈ loops f
  · rw [ite_eq_left ht,flag_one (identify ht hz),mul_one]
  rw [ite_eq_right ht,flag_zero (show loop f z ≠ T from fun he => ht (he ▸ listed f z)),mul_zero]

theorem two_expansion (f : Perm α) (T : Finset α) (h : ι → ℝ) :
    ∑ A ∈ loops f, (if A ⊆ T ∧ T \ A ∈ loops f then flow D T h A ^ 2 else 0) =
      2 * boxed T (twoShare D h) f := by
  have he (A : Finset α) (ha : A ∈ loops f) :
      A ⊆ T ∧ T \ A ∈ loops f ↔
      A ⊆ T ∧ (sealed f T ∧ (inside f T).card = 2) := by
    obtain ⟨x,hx⟩ := listed_nonempty ha
    apply and_congr_right
    intro hs
    rw [twin_iff (hs hx),Twin,identify ha hx,and_iff_right hs]
  have hh : ∀ A ∈ loops f, (if A ⊆ T ∧ T \ A ∈ loops f then flow D T h A ^ 2 else 0) =
      if A ⊆ T then (if sealed f T ∧ (inside f T).card = 2 then flow D T h A ^ 2 else 0) else 0 :=
    fun A ha => by simp only [he A ha,ite_and]
  rw [sum_congr rfl hh,← sum_filter,boxed,twoShare]
  by_cases hs : sealed f T
  · rw [ite_eq_left hs,hs.join]
    by_cases hn : (inside f T).card = 2
    · simp only [hs,hn,true_and,ite_true]
      change (∑ A ∈ inside f T, flow D T h A ^ 2) = _
      ring
    simp [hs,hn]
  simp [hs]

def exchangeTest (f : Perm α) (A B : Finset α) :=
  between D R A B ^ 2 * G (A ∪ B) (outside f (A ∪ B))

theorem pair_to_box (f : Perm α) :
    pairAll f (exchangeTest D R G f) =
      ∑ T, 2 * (boxed T (twoShare D (R T)) f * G T (outside f T)) := by
  let H := fun T A => flow D T (R T) A ^ 2 * G T (outside f T)
  have he (A : Finset α) (ha : A ∈ loops f) :
      ∑ B ∈ (loops f).erase A, exchangeTest D R G f A B =
      ∑ T, if A ⊆ T ∧ T \ A ∈ loops f then H T A else 0 := by
    obtain ⟨e,he⟩ := listed_nonempty ha
    have hi := partner_index e f (fun T _ => H T A)
    simp only [Twin,identify ha he] at hi
    refine Eq.trans ?_ hi
    refine sum_congr rfl fun B hb => ?_
    rw [exchangeTest,between,← bridge_flow D _ (distinct_loops ha (mem_erase.mp hb).2
      (mem_erase.mp hb).1.symm)]
  rw [pairAll,sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_assoc,← two_expansion]
  simp only [H,sum_mul,ite_mul,zero_mul]

theorem pull_box (hb : D.Built) (T : Finset α) :
    (fair ι).law.eval (fun a => boxed T (twoShare D (R T)) (D.run a) *
      G T (outside (D.run a) T)) =
    (fair ι).law.eval (fun a => (if T ∈ loops (D.run a) then halfNorm D (R T) T else 0) *
      G T (outside (D.run a) T)) := by
  let F := fun U => twoShare D (R T) U - oneShare D (R T) U
  have h (f : Perm α) :
      boxed T F f = boxed T (twoShare D (R T)) f - boxed T (oneShare D (R T)) f := by
    simp only [F,boxed]
    split <;> simp
  have he : (fair ι).law.eval (fun a => boxed T F (D.run a)) = 0 := by
    simp_rw [h]
    rw [Weighted.eval_sub,local_isometry D _ hb,sub_self]
  have ho := external_zero D T F (G T) hb he
  simp_rw [h,sub_mul] at ho
  rw [Weighted.eval_sub,sub_eq_zero] at ho
  simp_rw [listed_single]
  exact ho

end Mott.Wind.Probe
