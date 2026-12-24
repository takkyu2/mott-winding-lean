module

public import Mott.Cycles
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

/-! # Canonical occupations, particle labels and the time seam -/

@[expose] public section
noncomputable section

open Classical Finset Equiv

namespace Mott

abbrev Config (S : Type) (N : ℕ) := Fin N → S

/-- All occupations with canonical total N. -/
def Occ (S : Type) [Fintype S] (N : ℕ) := {n : S → ℕ // ∑ a, n a = N}

variable {S : Type} [Fintype S] {N : ℕ}

def number (u : Occ S N) (a : S) : ℕ := u.1 a

theorem number_sum (u : Occ S N) : ∑ a, number u a = N := u.2

theorem number_le (u : Occ S N) (a : S) : number u a ≤ N :=
  (single_le_sum (f := number u) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq (number_sum u)

@[ext] theorem occ_ext {u v : Occ S N} (h : ∀ a, number u a = number v a) :
    u = v := Subtype.ext (funext h)

instance occFintype : Fintype (Occ S N) :=
  Fintype.ofInjective (fun u a => (⟨number u a, Nat.lt_succ_of_le (number_le u a)⟩ : Fin (N+1)))
    (fun _ _ h => occ_ext fun a => congrArg Fin.val (congrFun h a))

instance occDecidableEq : DecidableEq (Occ S N) := Classical.typeDecidableEq _

/-- Number of ways to order indistinguishable particles at each occupied site. -/
def seamFactor (u : Occ S N) : ℕ := ∏ a, Nat.factorial (number u a)

theorem seamFactor_pos (u : Occ S N) : 0 < seamFactor u :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)

variable [DecidableEq S]

def occupation (x : Config S N) : Occ S N :=
  ⟨fun a => Fintype.card {i // x i = a}, by
    rw [← Fintype.card_sigma, Fintype.card_congr (sigmaFiberEquiv x), Fintype.card_fin]⟩

theorem number_eq (x : Config S N) (a : S) :
    number (occupation x) a = (univ.filter fun i => x i = a).card :=
  Fintype.card_subtype (fun i => x i = a)

theorem number_eq_sum (x : Config S N) (a : S) :
    number (occupation x) a = ∑ i, if x i = a then 1 else 0 := by
  rw [number_eq, ← sum_filter]
  simp

theorem occupation_surj : Function.Surjective (occupation (S := S) (N := N)) := by
  intro u
  let e : Fin N ≃ Σ a, Fin (number u a) :=
    Fintype.equivOfCardEq (by simp [number_sum])
  refine ⟨fun i => (e i).1, occ_ext fun a => ?_⟩
  let d : {p : Σ b, Fin (number u b) // p.1 = a} ≃ Fin (number u a) :=
    { toFun := fun p => p.2 ▸ p.1.2
      invFun := fun j => ⟨⟨a, j⟩, rfl⟩
      left_inv := by rintro ⟨⟨b, j⟩, (h : b = a)⟩; subst b; rfl
      right_inv := by intro j; rfl }
  exact (Fintype.card_congr ((e.subtypeEquivOfSubtype (p := fun p => p.1 = a)).trans d)).trans
    (Fintype.card_fin _)

theorem occupation_comp (x : Config S N) (σ : Wiring N) :
    occupation (x ∘ σ) = occupation x := by
  apply occ_ext
  intro a
  exact Fintype.card_congr (σ.subtypeEquivOfSubtype (p := fun i => x i = a))

/-- A seam is a bijection of actual labels, preserving their positions at the cut. -/
abbrev Seam (x y : Config S N) := {σ : Wiring N // x ∘ σ = y}

/-- All seam choices factor into independent site bijections, also for empty fibres. -/
def seamEquiv (x y : Config S N) : Seam x y ≃ (∀ a : S, {i // y i = a} ≃ {i // x i = a}) where
  toFun σ a := σ.1.subtypeEquiv (fun i => by
    change y i = a ↔ (x ∘ σ.val) i = a
    rw [σ.2])
  invFun e := ⟨ofFiberEquiv e, funext (ofFiberEquiv_map e)⟩
  left_inv σ := by apply Subtype.ext; ext i; rfl
  right_inv e := by
    funext a
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

theorem seam_count (x y : Config S N) :
    Fintype.card (Seam x y) =
      if occupation x = occupation y then seamFactor (occupation x) else 0 := by
  by_cases h : occupation x = occupation y
  · rw [ite_eq_left h, Fintype.card_congr (seamEquiv x y), Fintype.card_pi, h]
    refine prod_congr rfl fun a _ => ?_
    exact Fintype.card_equiv (Fintype.equivOfCardEq (congrArg (fun u => number u a) h.symm))
  · rw [ite_eq_right h, Fintype.card_eq_zero_iff]
    exact ⟨fun σ => h (by rw [← σ.2, occupation_comp])⟩

/-- The labelled representatives of one canonical occupation. -/
def labels (u : Occ S N) : Finset (Config S N) := univ.filter (fun x => occupation x = u)

@[simp] theorem mem_labels {u : Occ S N} {x : Config S N} :
    x ∈ labels u ↔ occupation x = u := by simp [labels]

theorem labels_nonempty (u : Occ S N) : (labels u).Nonempty := by
  obtain ⟨x, hx⟩ := occupation_surj u
  exact ⟨x, mem_labels.mpr hx⟩

theorem labels_count (u : Occ S N) :
    (labels u).card * seamFactor u = N.factorial := by
  obtain ⟨x, rfl⟩ := occupation_surj u
  calc
    _ = ∑ y, Fintype.card (Seam x y) := by
      simp_rw [seam_count, eq_comm (a := occupation x), ← sum_filter, sum_const, smul_eq_mul]
      rfl
    _ = N.factorial := by
      rw [← Fintype.card_sigma, Fintype.card_congr (sigmaFiberEquiv (fun σ : Wiring N => x ∘ σ)),
        Fintype.card_perm, Fintype.card_fin]

/-- Summing one label in a slot is independent of how the slots were numbered. -/
theorem seam_sum (x : Config S N) (f : Config S N → ℝ) :
    ∑ σ : Wiring N, f (x ∘ σ) =
      (seamFactor (occupation x) : ℝ) * ∑ y ∈ labels (occupation x), f y := by
  rw [← Fintype.sum_fiberwise (fun σ : Wiring N => x ∘ σ) (fun σ => f (x ∘ σ))]
  have h (y : Config S N) : ∑ σ : Seam x y, f (x ∘ σ.1) =
      if occupation y = occupation x then (seamFactor (occupation x) : ℝ) * f y else 0 := by
    rw [sum_congr rfl (g := fun _ => f y) (fun σ _ => congrArg f σ.2), sum_const, card_univ,
      nsmul_eq_mul, seam_count]
    split_ifs <;> simp_all
  simp_rw [h, ← sum_filter, ← mul_sum]
  rfl

end Mott
