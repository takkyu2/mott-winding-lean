module

public import Winding.ProbeFourth

/-! # Split resistances as the scale of the fourth moment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (h : ι → ℝ)
  {C₀ E : Finset α}

variable {c : Toss ι}

def cutTest (x y : α) (B : Finset α) :=
  flag (x ∈ B ∧ y ∉ B) + flag (y ∈ B ∧ x ∉ B)

def resistance (T : Finset α) (e x y : α) :=
  twins D T e (cutTest x y) / chance D T e

omit [Fintype α] in
theorem cut_triangle (x y z : α) (B : Finset α) :
    cutTest x z B ≤ cutTest x y B + cutTest y z B := by
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> by_cases hz : z ∈ B <;>
    norm_num [cutTest,flag,hx,hy,hz]

theorem resistance_triangle (hc : loop (D.run c) e = T) (x y z : α) :
    resistance D T e x z ≤ resistance D T e x y + resistance D T e y z := by
  unfold resistance
  rw [← add_div,← twins_add]
  exact div_le_div_of_nonneg_right (twins_mono D (fun _ _ => cut_triangle _ _ _ _))
    (chance_pos D hc).le

theorem mixed_eq (B : Finset α) :
    let r := signed D univ h
    mixed D h B =
      (1/8) * ∑ x, ∑ y, (r x ^ 2 * r y ^ 2) * cutTest x y B := by
  let r := signed D univ h
  let t := fun x y => if x ∈ B ∧ y ∉ B then r x ^ 2 * r y ^ 2 else 0
  have he (x y : α) :
      r x ^ 2 * r y ^ 2 * cutTest x y B = t x y + t y x := by
    simp only [cutTest,flag,t,mul_add,mul_ite,mul_one,mul_zero,mul_comm (r y ^ 2)]
  have hs : ∑ x, ∑ y, t x y = (∑ x ∈ B, r x ^ 2) * ∑ y ∈ univ \ B, r y ^ 2 := by
    have hu : B = univ.filter (fun x => x ∈ B) := by ext; simp
    have hv : univ \ B = univ.filter (fun y => y ∉ B) := by ext; simp
    rw [sum_mul,hv]
    conv_rhs => lhs; rw [hu]
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ B
    · simp only [t,hx,true_and,ite_true,mul_sum,sum_filter,mul_ite,mul_zero]
    simp [t,hx]
  change ((∑ x ∈ B, r x ^ 2) / 2) * ((∑ y ∈ univ \ B, r y ^ 2) / 2) =
    (1/8) * ∑ x, ∑ y, (r x ^ 2 * r y ^ 2) * cutTest x y B
  simp_rw [he,sum_add_distrib]
  rw [sum_comm (f := fun x y => t y x),hs]
  ring

theorem mixed_bound (hc : loop (D.run c) e = univ) {K : ℝ}
    (hk : ∀ x y, signed D univ h x ≠ 0 → signed D univ h y ≠ 0 →
       resistance D univ e x y ≤ K) :
    twins D univ e (mixed D h) ≤
      chance D univ e * K * halfMass (signed D univ h) univ ^ 2 / 2 := by
  let r := signed D univ h
  have he (x y : α) :
      (r x ^ 2 * r y ^ 2) * twins D univ e (cutTest x y) ≤
      (r x ^ 2 * r y ^ 2) * (K * chance D univ e) := by
    by_cases hx : r x = 0
    · simp [hx]
    by_cases hy : r y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (chance_pos D hc)).mp (hk x y hx hy)) (by positivity)
  rw [funext (mixed_eq D h),twins_mul,twins_sum D univ e univ
    (fun x B => ∑ y, (r x ^ 2 * r y ^ 2) * cutTest x y B)]
  have h1 (x : α) : twins D univ e (fun B => ∑ y, (r x ^ 2 * r y ^ 2) * cutTest x y B) ≤
      ∑ y, (r x ^ 2 * r y ^ 2) * (K * chance D univ e) := by
    rw [twins_sum D univ e univ (fun y B => (r x ^ 2 * r y ^ 2) * cutTest x y B)]
    exact sum_le_sum fun y _ => by rw [twins_mul]; exact he x y
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun x _ => h1 x))
    (by norm_num : (0:ℝ) ≤ 1/8))
  simp only [← sum_mul,← mul_sum,halfMass,r]
  exact le_of_eq (by ring)

/-- A volume-independent upper bound on split resistances is needed only
on charges in use. -/
theorem resistance_fourth (hb : D.Built) (hc : loop (D.run c) e = univ) {K : ℝ}
    (hk : ∀ x y, signed D univ h x ≠ 0 → signed D univ h y ≠ 0 →
       resistance D univ e x y ≤ K) :
    twins D univ e (fun B => flow D univ h B ^ 4) ≤
      6 * chance D univ e * K * halfNorm D h univ ^ 2 := by
  have he := mixed_bound D h hc hk
  rw [global_half D h hb] at he
  linarith only [he,fourth_le D h hb hc]

end Mott.Wind.Probe
