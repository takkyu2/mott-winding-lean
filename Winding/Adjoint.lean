module

public import Winding.KernelRows

/-! # The switch field solves the adjoint equation for the forward kernel -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {A B S : Finset α} {q d : α → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def pairingGap (B : Finset α) (e : α) (q p : α → ℝ) (c : Toss ι) (z : α) :=
  if z ∈ B then entering D B e q z * kernelAverage D B p z -
    field D B e q (D.run c z) * p (D.run c z) else 0

theorem pairing_gate (hb : D.Built) (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) (p : α → ℝ) (i : ι) :
    pairingGap D B e q p c (D.left i) + pairingGap D B e q p c (D.right i) = 0 := by
  have hi : B ∈ loops (D.run c) := hc ▸ listed _ _
  have ht : closes D B c := fun x hx => (loop_closed hi x).mpr hx
  by_cases h : D.left i ∈ B ∧ D.right i ∈ B
  · obtain ⟨hl,hr⟩ := switch_law D hb hc h.1 h.2 hq
    obtain ⟨pl,pr⟩ := forward_pair D hb ht h.1 h.2 p
    rw [pairingGap,pairingGap,ite_eq_left h.1,ite_eq_left h.2,hl,hr,pl,pr]
    unfold entering
    ring
  have hu (z : α) (hz : z = D.left i ∨ z = D.right i) : pairingGap D B e q p c z = 0 := by
    unfold pairingGap
    split
    next hv => rw [idle_gate D hb hc hq hv hz h,forward_idle D hb hc hv hz h,sub_self]
    rfl
  rw [hu _ (.inl rfl),hu _ (.inr rfl),zero_add]

/-- In matrix notation, (1-Kᵀ)j = q where j is the field plus q. -/
theorem adjoint_identity (hb : D.Built) (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) (p : α → ℝ) :
    ∑ x ∈ B, entering D B e q x * (p x - kernelAverage D B p x) =
      ∑ x ∈ B, q x * p x := by
  have hi : B ∈ loops (D.run c) := hc ▸ listed _ _
  have ht : closes D B c := fun x hx => (loop_closed hi x).mpr hx
  have hu : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) →
      pairingGap D B e q p c z = 0 := by
    intro z hl hr
    unfold pairingGap
    split
    next hz =>
      rw [unbranched D hc hq hz (fun a _ => hb.other z hl hr a c),
        forward_deterministic D ht hz (fun a _ => hb.other z hl hr a c),entering,sub_self]
    rfl
  have he : ∑ z, pairingGap D B e q p c z = 0 := by
    rw [← sum_inputs D hb _ hu]
    exact sum_eq_zero fun i _ => pairing_gate D hb hc hq p i
  unfold pairingGap at he
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
    loop_sum hi (fun z => field D B e q z * p z),sub_eq_zero] at he
  simp only [mul_sub,sum_sub_distrib]
  rw [he,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by unfold entering; ring

end Mott.Wind
