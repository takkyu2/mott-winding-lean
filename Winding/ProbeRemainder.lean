module

public import Winding.ProbeOffset

/-! # Contact squares and the Pfaffian of the four-cycle contact matrix -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (h : ι → ℝ)
  {C₀ E : Finset α}

theorem third_remainder (p q r a b c u v w x y z : ℝ)
    (hs : p + q + r = 0) (ha : u = a + x + y) (hb : v = x + b + z)
    (hc : w = y + z + c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    u*q*r + v*p*r + w*p*q ≤ a*q*r + b*p*r + c*p*q := by
  rw [ha,hb,hc]
  have he : r = -p - q := by linarith
  rw [he]
  linarith only [mul_nonneg hx (sq_nonneg (p+q)),mul_nonneg hy (sq_nonneg q),
    mul_nonneg hz (sq_nonneg p)]

set_option maxHeartbeats 500000 in
theorem fourth_remainder (p q r s a b c x y z : ℝ)
    (hp : p = a + (b+c)) (hq : q = -a + (x+y))
    (hr : r = -b + (-x+z)) (hs : s = -c + (-y+ -z)) :
    p*q*r*s ≤ -(a^2*r*s + b^2*q*s + c^2*q*r + x^2*p*s + y^2*p*r + z^2*p*q) := by
  rw [hp,hq,hr,hs]
  exact sub_nonneg.mp (by
    convert sq_nonneg (a*z-b*y+c*x) using 1
    ring)

theorem distinct_loops (ha : A ∈ loops f) (hb : B ∈ loops f) (hn : A ≠ B) :
    Disjoint A B := disjoint_left.mpr fun _ hx hy =>
  hn ((identify ha hx).symm.trans (identify hb hy))

theorem triple_le (hb : D.Built) (hn : (loops f).card = 3) :
    (circuitPoly (signed D univ h) f).coeff 4 ≤ offset D h (loops f) := by
  obtain ⟨A,B,C₀,hab,hac,hbc,hs⟩ := card_eq_three.mp hn
  have ha : A ∉ ({B,C₀} : Finset (Finset α)) := by simp [hab,hac]
  have row (P : Finset α) := (contact_row D h hb f P).symm
  simp only [hs,sum_insert ha,sum_pair hbc] at row
  have sumQ : netCharge (signed D univ h) A + netCharge (signed D univ h) B +
      netCharge (signed D univ h) C₀ = 0 := by
    simp only [← bridge_row D h f,hs,sum_insert ha,sum_pair hbc,bridge_self,
      bridge_swap D h A B,bridge_swap D h A C₀,bridge_swap D h B C₀]
    ring
  rw [circuitPoly,hs,prod_insert ha,prod_pair hbc,triple_coefficient _ _ _ _ (by linarith only [sumQ]),
    offset_triple D h ha hbc]
  apply third_remainder _ _ _ _ _ _ _ _ _ (contact D h A B) (contact D h A C₀) (contact D h B C₀)
    sumQ _ _ _ (contact_pos _ _ _ _) (contact_pos _ _ _ _) (contact_pos _ _ _ _)
  · simpa only [contact_self,add_assoc] using row A
  · simpa only [contact_self,add_assoc,contact_swap D h A B] using row B
  · simpa only [contact_self,add_assoc,contact_swap D h A C₀,contact_swap D h B C₀] using row C₀

theorem quad_le (hn : (loops f).card = 4) :
    (circuitPoly (signed D univ h) f).coeff 4 ≤ offset D h (loops f) := by
  obtain ⟨A,B,C₀,E,hab,hac,hae,hbc,hbe,hce,hs⟩ := card_eq_four.mp hn
  have ha : A ∉ ({B,C₀,E} : Finset (Finset α)) := by simp [hab,hac,hae]
  have hb : B ∉ ({C₀,E} : Finset (Finset α)) := by simp [hbc,hbe]
  have ma : A ∈ loops f := by simp [hs]
  have mb : B ∈ loops f := by simp [hs]
  have mc : C₀ ∈ loops f := by simp [hs]
  have me : E ∈ loops f := by simp [hs]
  rw [circuitPoly,hs,prod_insert ha,prod_insert hb,prod_pair hce,quadruple_coefficient,
    offset_quad D h ha hb hce (distinct_loops ma mb hab) (distinct_loops ma mc hac)
      (distinct_loops ma me hae) (distinct_loops mb mc hbc) (distinct_loops mb me hbe)
      (distinct_loops mc me hce)]
  apply fourth_remainder <;>
    simp only [← bridge_row D h f,hs,sum_insert ha,sum_insert hb,sum_pair hce,bridge_self,
      bridge_swap D h A B,bridge_swap D h A C₀,bridge_swap D h A E,
      bridge_swap D h B C₀,bridge_swap D h B E,bridge_swap D h C₀ E,zero_add,add_zero]

end Mott.Wind.Probe
