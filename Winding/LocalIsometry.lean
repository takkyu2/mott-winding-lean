module

public import Winding.MaskIntegral
public import Winding.CycleCounts

/-! # Isometry without a root in the observables -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}

variable (D : Switches ι α) (h : ι → ℝ) {a : Toss ι}

def halfNorm (T : Finset α) := ∑ j ∈ gates D T, h j ^ 2

def twoShare (U : Finset (Finset α)) :=
  if U.card = 2 then (∑ A ∈ U, flow D (joinSet U) h A ^ 2) / 2 else 0

def oneShare (U : Finset (Finset α)) :=
  if U.card = 1 then halfNorm D h (joinSet U) else 0

omit [Fintype α] in
theorem flow_compl (ha : A ⊆ T) :
    flow D T h A = -flow D T h (T \ A) := by
  rw [← signed_sum,← signed_sum,eq_neg_iff_add_eq_zero,add_comm,
    sum_sdiff ha,signed_zero]

theorem boxed_one (he : e ∈ T) (f : Perm α) :
    boxed T (oneShare D h) f = halfNorm D h T * flag (loop f e = T) := by
  rw [boxed,oneShare,← single_iff he]
  by_cases hs : sealed f T
  · rw [ite_eq_left hs,hs.join]
    simp [hs,flag]
  simp [hs,flag]

theorem boxed_two (he : e ∈ T) (f : Perm α) :
    boxed T (twoShare D h) f =
      if Twin f T e then flow D T h (T \ loop f e) ^ 2 else 0 := by
  by_cases ht : Twin f T e
  · have hs : sealed f T := ht.closed
    rw [boxed,twoShare,ite_eq_left hs,hs.join,
      ite_eq_left ((twin_iff he).mpr ht).2,ite_eq_left ht,twin_shape ht,
      sum_pair (off_ne ht),flow_compl D h ht.1]
    ring
  have hh := mt (twin_iff he).mp ht
  rw [boxed,twoShare,ite_eq_right ht]
  split
  next hs => exact ite_eq_right (fun h => hh ⟨hs,h⟩)
  rfl

omit [Fintype α] [Fintype ι] in
theorem flip_coin (i : ι) (a : Toss ι) :
    ∃ b, FlipAt (D.run a) (D.run b) (D.left i) (D.right i) := by
  let b := Function.update a i (!a i)
  refine ⟨b,D.toggle i a b ?_ ?_⟩
  · intro j hj
    rw [mem_singleton] at hj
    exact (Function.update_of_ne hj _ _).symm
  simp [b]

theorem impossible_zero (ht : Twin (D.run a) T e)
    (hn : ¬ ∃ b, loop (D.run b) e = T) :
    flow D T h (T \ loop (D.run a) e) = 0 := by
  rw [← neg_eq_zero,← flow_compl D h ht.1]
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
  obtain ⟨b,hb⟩ := flip_coin D j a
  have he : D.left j ∈ loop (D.run a) e ↔ D.right j ∈ loop (D.run a) e :=
    ⟨fun hx => by_contra fun hy => hn ⟨b,twin_join hb ht hx (mem_sdiff.mpr ⟨hr,hy⟩)⟩,
     fun hx => by_contra fun hy => hn ⟨b,twin_join hb.swap ht hx (mem_sdiff.mpr ⟨hl,hy⟩)⟩⟩
  simp [signAt,he]

theorem local_isometry (hb : D.Built) (T : Finset α) :
    (fair ι).law.eval (fun a => boxed T (twoShare D h) (D.run a)) =
      (fair ι).law.eval (fun a => boxed T (oneShare D h) (D.run a)) := by
  rcases eq_empty_or_nonempty T with rfl|⟨e,he⟩
  · simp [boxed,sealed_empty,twoShare,oneShare]
  simp_rw [boxed_one D h he,boxed_two D h he]
  by_cases ht : ∃ b, loop (D.run b) e = T
  · obtain ⟨b,hb'⟩ := ht
    rw [Weighted.eval_mul,← Weighted.event_flag,mul_comm]
    exact isometry D hb hb' h
  refine Weighted.eval_congr _ fun a _ => ?_
  rw [flag_zero (fun h => ht ⟨a,h⟩),mul_zero]
  split
  next ha => rw [impossible_zero D h ha ht,zero_pow (by decide : 2 ≠ 0)]
  rfl

end Mott.Wind.Probe
