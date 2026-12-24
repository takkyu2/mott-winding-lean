module

public import Winding.FockBudget
public import Winding.GateDet

/-! # Preservation of the scalar product between two cuts, even in different outcomes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {a b c : Toss ι} {i j : ι} {A B T : Finset α} {p : α}

omit [Fintype α] [Fintype ι] in
theorem wiring_inputs (hb : D.Built) (i : ι) (a b : Toss ι) (hn : a i ≠ b i) :
    D.run a (D.left i) = D.run b (D.right i) ∧ D.run a (D.right i) = D.run b (D.left i) := by
  obtain ⟨u,v,hg⟩ := hb.pair i
  rw [hg.left,hg.right,hg.right,hg.left]
  cases ha : a i <;> cases h : b i <;> simp_all

omit [Fintype α] [Fintype ι] in
theorem wiring_equal (hb : D.Built) (i : ι) (a b : Toss ι) (he : a i = b i) :
    D.run a (D.left i) = D.run b (D.left i) ∧ D.run a (D.right i) = D.run b (D.right i) := by
  obtain ⟨u,v,hg⟩ := hb.pair i
  rw [hg.left,hg.left,hg.right,hg.right,he]
  simp

theorem cuts_dot (hb : D.Built) (ha : sealed (D.run a) A) (hb' : sealed (D.run b) B) :
    ∑ i, (sign (a i) * signAt D A i) * (sign (b i) * signAt D B i) =
      ∑ i, signAt D A i * signAt D B i := by
  let r := fun x => flag (x ∈ A) * flag (x ∈ B)
  let f := fun x => r x - r (D.run a x)
  have he (x : α) (hl : ∀ i, x ≠ D.left i) (hr : ∀ i, x ≠ D.right i) : f x = 0 := by
    unfold f r
    rw [hb.other x hl hr a b]
    have ht : D.run b x ∈ A ↔ x ∈ A := by rw [hb.other x hl hr b a,ha]
    rw [ht,hb',sub_self]
  have hz : ∑ i, (f (D.left i) + f (D.right i)) = 0 := by
    rw [sum_inputs D hb f he]
    unfold f
    rw [sum_sub_distrib,Equiv.sum_comp,sub_self]
  rw [← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans ?_ (show (-2:ℝ) * ∑ i, (f (D.left i) + f (D.right i)) = 0 by rw [hz,mul_zero])
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hx {x y : α} (hs : D.run a x = D.run b y) :
      f x = flag (x ∈ A) * flag (x ∈ B) - flag (x ∈ A) * flag (y ∈ B) := by
    unfold f r
    rw [ha,hs,hb']
  by_cases hn : a i = b i
  · obtain ⟨hl,hr⟩ := wiring_equal D hb i a b hn
    rw [hx hl,hx hr,hn]
    rw [mul_mul_mul_comm,sign_cancel]
    ring
  obtain ⟨hl,hr⟩ := wiring_inputs D hb i a b hn
  have hs : sign (a i) * sign (b i) = -1 := by linarith [diff_sign hn]
  rw [mul_mul_mul_comm,hs]
  rw [hx hl,hx hr,signAt,signAt]
  ring

end Mott.Wind.Fock
