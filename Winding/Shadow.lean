module

public import Mott.Clocked
public import Mott.Reservoir
public import Mott.Short

/-! # Counting the shadow on a single physical cut

The number of stamps in a clock may diverge as the coupling shrinks.
Counting the whole space-time shadow would lose uniformity. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
variable {α : Type} [Finite α] [DecidableEq α] {f : Perm α} {P T : Finset α}
  {t N M p : ℕ} {i j : α}

theorem short_previous (h : Short f t i j) (hi : i ∈ P) (hj : j ∈ P) (hn : i ≠ j) :
    Short f t i ((nextPin f P).symm j) := by
  obtain ⟨a,ha,he⟩ := h
  have he' : ∃ u : ℕ, u+1 ≤ a ∧ (f.symm^(u+1)) j ∈ P := by
    cases a with
    | zero => exact (hn he).elim
    | succ a =>
      refine ⟨_,le_rfl,?_⟩
      rw [← he,show f.symm = f⁻¹ from rfl,inv_pow]
      simpa using hi
  let b := Nat.find he'
  have hb : b+1 ≤ a := (Nat.find_spec he').1
  have hv : (nextPin f P).symm j = (f.symm^(b+1)) j :=
    (hitsExit_iff hj f.symm (· = (f.symm^(b+1)) j)).mp
      ⟨b,(Nat.find_spec he').2,rfl,fun r hr hm => Nat.find_min he' hr ⟨by omega,hm⟩⟩
  refine ⟨a-(b+1),by omega,?_⟩
  rw [hv,← he,show f.symm = f⁻¹ from rfl,inv_pow]
  apply (f^(b+1)).injective
  rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le hb,← Perm.mul_apply,mul_inv_cancel]
  rfl

variable {ι : Type} [DecidableEq ι] {D : Switches ι (Port p N M)}

def cutShadow (f : Perm (Port p N M)) (t : ℕ) (E : Finset (Port p N M)) :=
  (shadow f (t*((M+1)*(N+1))) E).filter fun z => z.1 = (0,0)

theorem shadow_cut (h : Clocked D) (c : Toss ι) (t : ℕ) (E : Finset (Port p N M)) :
    (cutShadow (D.run c) t E).card ≤ (t+1)*E.card := by
  let k := (M+1)*(N+1)
  have hk : 0 < k := by unfold k; positivity
  let a := fun z : ℕ × Port p N M => back (D.run c) z.2 (serial z.2.1 + k*z.1)
  refine card_le_card_of_surjOn a ?_ |>.trans_eq (show ((range (t+1)) ×ˢ E).card =
    (t+1)*E.card by rw [card_product,card_range])
  intro x hx
  obtain ⟨hx,hz⟩ := mem_filter.mp hx
  simp only [shadow,mem_image] at hx
  obtain ⟨⟨m,z⟩,hm,rfl⟩ := hx
  obtain ⟨hm,he⟩ := mem_product.mp hm
  have hm' : m ≤ t*k := Nat.le_of_lt_succ (mem_range.mp hm)
  have ht' : m / k ≤ t := (Nat.div_le_iff_le_mul_add_pred hk).mpr (by rw [mul_comm k t]; omega)
  have hf : (D.run c ^ m).symm z = back (D.run c) z m := by
    change ((D.run c ^ m)⁻¹ : Perm _) z = ((D.run c)⁻¹ ^ m : Perm _) z
    rw [inv_pow]
  change ((D.run c ^ m).symm z).1 = (0,0) at hz
  rw [hf,h.back_time] at hz
  have hr : m % k = serial z.1 := by
    simpa only [hz,show serial ((0,0) : Stamp N M) = 0 by simp,zero_add] using rewind_mod z.1 m
  refine ⟨(m/k,z),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht'),he⟩,?_⟩
  change back (D.run c) z (serial z.1+k*(m/k)) = (D.run c ^ m).symm z
  rw [hf,← hr,Nat.mod_add_div]

end Mott.Wind
