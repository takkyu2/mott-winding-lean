module

public import Winding.RowRisk

/-! # The intersection of the two usable sets has enough sites in both coordinate systems -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}

variable {i : Axis} {a j m : ℕ} {η : ℝ} {A' : Point → Prop}


def located (ℓ : Layout H) (i : Axis) (A A' : Point → Prop) (X : Point) :=
  ℓ.useful A (shift i (stride ℓ) X) ∧ ℓ.useful A' X

def exchange (ℓ : Layout H) (i : Axis) (A A' : Point → Prop) :=
  (stakes ℓ i 0).filter (located ℓ i A A')

theorem exchange_size (h : Climb ℓ g u z L) (ha : stocked ℓ i A) (ha' : stocked ℓ i A') :
    slots ℓ ≤ 2 * (exchange ℓ i A A').card := by
  have h₁ := stakes_ok h le_rfl ha.1 ha.2.2
  have h₂ := stakes_ok h (Nat.zero_le _) ha'.1 ha'.2.1
  rw [← stake_shift,sum_image (shift_inj i _).injOn] at h₁
  have hi (X) (_ : X ∈ stakes ℓ i 0) : (1:ℝ) ≤ flag (located ℓ i A A' X) +
      (flag (¬ℓ.useful A (shift i (stride ℓ) X)) + flag (¬ℓ.useful A' X)) := by
    unfold located flag
    split_ifs <;> norm_num; tauto
  have he := sum_le_sum hi
  rw [sum_add_distrib,sum_add_distrib,flag_count _ (located ℓ i A A'),sum_const,
    nsmul_eq_mul,mul_one,stakes_card] at he
  unfold exchange
  exact_mod_cast (show (slots ℓ:ℝ) ≤ 2*((stakes ℓ i 0).filter (located ℓ i A A')).card by
    linarith only [he,h₁,h₂,Nat.cast_nonneg (α := ℝ) (slots ℓ)])

def central (ℓ : Layout H) := center H ℓ.B (fun _ => (0 : Fin 1))

theorem central_deep (hw : 80*ℓ.B ≤ H) (X : Point) :
    Deep H (36*ℓ.B) X (central ℓ X) :=
  center_deep (by have := ℓ.speed; omega) _ _

theorem volume_slots (h : Climb ℓ g u z L) (hw : 4*m ≤ 2^(8*u)) : m ≤ ℓ.capacity := by
  have he : 8*u ≤ ℓ.n := by rw [h.depth]; exact Nat.mul_le_mul_right _ (by
    have := h.radix.size; omega)
  exact (show m ≤ 2^(8*u) by omega).trans (Nat.pow_le_pow_right (by decide) he)

theorem exchange_depot (h : Climb ℓ g u z L) (ha : stocked ℓ i A) (ha' : stocked ℓ i A')
    (hw : 4*m ≤ 2^(8*u)) (hb : 80*ℓ.B ≤ H) (ht : 0 < η) (hd : 1 ≤ (m:ℝ)*η) :
    Depot ℓ A' m η (exchange ℓ i A A') (central ℓ) := by
  have he := exchange_size h ha ha'
  rw [slots_eq,Nat.mul_assoc 256] at he
  have hℓ := Nat.mul_le_mul_right ℓ.capacity (volume_slots h hw)
  have hm : 2*(m*ℓ.capacity) ≤ (exchange ℓ i A A').card := by omega
  refine ⟨fun _ hx => (mem_filter.mp hx).2.2,fun X _ => central_deep hb X,
    stakes_light (i := i) (a := 0) h (filter_subset _ _),hm,?_⟩
  have hu : (m:ℝ)*ℓ.capacity ≤ (exchange ℓ i A A').card := by
    exact_mod_cast (by omega : m*ℓ.capacity ≤ (exchange ℓ i A A').card)
  have hi := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) ℓ.capacity)
  linarith only [hi,mul_le_mul_of_nonneg_right hu ht.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (exchange ℓ i A A').card) ht.le]

theorem shift_tile (hy : y ∈ tiles H X) (i : Axis) :
    shift i (stepSize ℓ) y ∈ tiles H (shift i (stride ℓ) X) := by
  rw [tiles_cube] at hy ⊢
  apply cube_mem.mpr
  intro j
  have hi := cube_mem.mp hy j
  simp only [shift,stepSize,Nat.add_mul]
  split <;> simp only [Nat.zero_mul,Nat.add_zero,Nat.mul_comm (stride ℓ)] <;> omega

variable {ι : Type} [DecidableEq ι] {p : ℕ}
  {F F' : Atlas ι p N M H}

theorem exchange_connect (hb : 80*ℓ.B ≤ H)
    (hr : ∀ c, F.machine.run c = F'.machine.run c)
    (hn : ∀ y, F'.name y = F.name (shift i (stepSize ℓ) y)) :
    Connect F F' ℓ A (exchange ℓ i A A') (central ℓ) (shift i (stride ℓ)) := by
  refine ⟨fun _ hx => (mem_filter.mp hx).2.1,(shift_inj _ _).injOn,?_,hr,?_⟩
  · intro U hu hm
    apply stakes_spread (i := i) (a := stride ℓ)
    · rw [← stake_shift]
      exact image_mono _ (hu.trans (filter_subset _ _))
    exact card_image_le.trans hm.le
  intro X _ y hy
  have he : Deep H 0 X y := (central_deep hb X).shift (cluster_near hy) (by omega)
  refine ⟨_,shift_tile (deep_zero.mp he) i,?_⟩
  rw [Atlas.mark,Atlas.mark,hn]

end Mott.Wind
